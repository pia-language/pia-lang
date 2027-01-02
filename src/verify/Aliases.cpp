// Encoder's methods for buffers, their aliases and faces.
#include "verify/Encoder.h"

namespace pia::verify {

// Records that `b`, which `at` made, is `source` where `cond` holds; a
// null `cond` says that it may be. `live` says that two of `at`'s
// results are.
void Encoder::noteAlias(Value b, Value cond, Value source, bool exact,
                        Operation *at, bool live) {
  source = same(source);
  Value root = rootOf(source);
  if (root == b)
    return;
  llvm::SmallVector<Alias> found;
  llvm::SmallVector<Value, 2> roots{root};
  if (auto f = faces_.find(root); f != faces_.end())
    roots.push_back(f->second.bytes);
  // A face's key is no value of the code: its bytes are.
  if (live || usedAfter(roots.back(), at))
    found.push_back({cond, source, exact, roots});
  // What the source may be itself, `b` may be.
  if (auto it = aliasOf_.find(root); it != aliasOf_.end())
    for (const Alias &a : it->second)
      if (live || llvm::any_of(a.roots, [&](Value r) {
            return !faces_.count(r) && usedAfter(r, at);
          }))
        found.push_back({cond ? andOf(cond, a.cond) : a.cond,
                         source == root ? a.source : source, exact && a.exact,
                         a.roots});
  if (!found.empty())
    aliasOrder_.try_emplace(b, aliasOrder_.size());
  for (Alias &a : found) {
    if (!cond)
      a.cond = a.cond ? andOf(a.cond, declare(boolType(), "", false))
                      : declare(boolType(), "", false);
    for (Value r : a.roots)
      aliases_[r].insert(b);
    // One buffer reached in two ways is one alias.
    llvm::SmallVector<Alias> &known = aliasOf_[b];
    auto twin = llvm::find_if(known, [&](const Alias &k) {
      return k.source == a.source && k.exact == a.exact && k.roots == a.roots;
    });
    if (twin == known.end())
      known.push_back(std::move(a));
    else
      twin->cond = orOf(twin->cond, a.cond);
  }
}

// The bytes under a face, or `r` itself.
Value Encoder::bytesOf(Value r) {
  auto f = faces_.find(r);
  return f == faces_.end() ? r : f->second.bytes;
}

// Whether the write that this op says a loan's lender had was passed on
// to the loan, which is known to be the buffer written, or not, by a
// condition (#1797).
bool Encoder::passedOn(contract::HavocOthersOp h) {
  Value by = h.getOwner();
  if (!by || !h->hasAttr("pia.lent") || h->hasAttr("pia.cells"))
    return false;
  Value root = rootOf(h.getBuffer()), w = rootOf(by);
  return tracksAlias(root, bytesOf(w)) || tracksAlias(w, bytesOf(root));
}

// Whether a write to `other` reaches `b` as one of its aliases.
bool Encoder::tracksAlias(Value b, Value other) {
  auto it = aliasOf_.find(b);
  return it != aliasOf_.end() && llvm::any_of(it->second, [&](const Alias &a) {
           return llvm::is_contained(a.roots, other);
         });
}

// Passes what `root` holds now on to the buffers that may be it.
void Encoder::aliasWritten(Value root) {
  if (aliasOf_.empty() || keepAliases_)
    return;
  bool precise = std::exchange(preciseWrite_, false);
  Value arr = arrays_.lookup(root);
  llvm::SmallVector<Value> written{root};
  if (auto it = aliasOf_.find(root); it != aliasOf_.end()) {
    llvm::SmallVector<Alias> from = it->second;
    for (const Alias &a : from)
      for (Value r : a.roots) {
        Value old = arrays_.lookup(r);
        if (!old)
          continue;
        Value now;
        Value off = views_.lookup(a.source), len = lengths_.lookup(a.source);
        if (a.exact && arr && a.source == r && arr.getType() == old.getType())
          now = arr;
        else if (a.exact && rootOf(a.source) == r && !faces_.count(r) && off &&
                 len)
          now = writtenThrough(old, off, len);
        else
          now = declare(old.getType(), "", false);
        writeArray(r, ite(a.cond, now, old));
        forgetInner(r);
        written.push_back(r);
      }
  }
  refreshAliases(written, root);
  preciseWrite_ = precise;
}

// Reads the buffers that may be `root`, but `except`, again from it.
void Encoder::refreshAliases(Value root, Value except) {
  if (aliases_.count(root))
    refreshAliases(llvm::ArrayRef<Value>(root), except);
}

// Reads the buffers that may be one of `written` again, but `except`, and
// those that may be one of them. Each is read once, after what it may
// be: a chain of `if`s has a path through every subset of its buffers.
void Encoder::refreshAliases(llvm::ArrayRef<Value> written, Value except) {
  if (keepAliases_)
    return;
  llvm::DenseSet<Value> now(written.begin(), written.end());
  llvm::SetVector<Value> readers;
  llvm::SmallVector<Value> todo(written.begin(), written.end());
  while (!todo.empty())
    if (auto it = aliases_.find(todo.pop_back_val()); it != aliases_.end())
      for (Value b : it->second)
        if (b != except && readers.insert(b))
          todo.push_back(b);
  if (readers.empty())
    return;
  bool precise = std::exchange(preciseWrite_, false);
  llvm::SmallVector<Value> order = readers.takeVector();
  llvm::sort(order, [&](Value a, Value b) {
    return aliasOrder_.lookup(a) < aliasOrder_.lookup(b);
  });
  for (Value b : order) {
    Value arr = arrays_.lookup(b);
    if (!arr)
      continue;
    llvm::SmallVector<Alias> from;
    llvm::copy_if(aliasOf_[b], std::back_inserter(from), [&](const Alias &a) {
      return llvm::any_of(a.roots, [&](Value r) { return now.contains(r); });
    });
    // One that may be a buffer in some unknown way holds anything: what
    // the others say of it adds nothing.
    if (llvm::any_of(from, [](const Alias &a) { return !a.exact; })) {
      arr = declare(arr.getType(), "", false);
      from.clear();
    }
    for (const Alias &a : from) {
      Value read = a.exact ? calleeArray(a.source) : Value();
      if (!read || read.getType() != arr.getType())
        read = declare(arr.getType(), "", false);
      arr = ite(a.cond, read, arr);
    }
    writeArray(b, arr);
    forgetInner(b);
    now.insert(b);
  }
  preciseWrite_ = precise;
}

// A buffer that may have been written under another value: its elements'
// lengths, or its slots' states, are unknown.
void Encoder::forgetInner(Value b, bool slots) {
  if (!slots && !innerLengths_.count(b))
    return;
  innerLengths_[b] =
      declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false);
}

// An element of `root` was moved out, which changes only what its slots
// hold.
void Encoder::slotsChanged(Value root) {
  if (aliasOf_.empty())
    return;
  llvm::SetVector<Value> others;
  auto readersOf = [&](Value r) {
    if (auto it = aliases_.find(r); it != aliases_.end())
      others.insert(it->second.begin(), it->second.end());
  };
  readersOf(root);
  for (const Alias &a : aliasOf_.lookup(root))
    for (Value r : a.roots) {
      others.insert(r);
      readersOf(r);
    }
  for (Value b : others)
    if (b != root && arrays_.count(b))
      forgetInner(b, /*slots=*/true);
}

const Encoder::Path &Encoder::pathOf(mlir::Block *block) {
  auto [it, fresh] = blockPaths_.try_emplace(block);
  if (!fresh)
    return it->second;
  Path path;
  if (Operation *parent = block->getParentOp()) {
    path = pathOf(parent);
    mlir::Region *region = block->getParent();
    path.push_back(region->getRegionNumber());
    unsigned i = 0;
    for (mlir::Block &b : *region) {
      if (&b == block)
        break;
      ++i;
    }
    path.push_back(i);
  } else {
    path.push_back(block == &faceKeys_ ? 0 : 1);
  }
  // try_emplace's iterator may have moved while the parents were added.
  return blockPaths_[block] = std::move(path);
}

Encoder::Path Encoder::pathOf(Operation *op) {
  mlir::Block *block = op->getBlock();
  if (!block)
    return {2};
  if (!opIndex_.count(op)) {
    unsigned i = 0;
    for (Operation &o : *block)
      opIndex_[&o] = i++;
  }
  Path path = pathOf(block);
  path.push_back(1 + opIndex_.lookup(op));
  return path;
}

Encoder::Path Encoder::pathOf(Value v) {
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    Path path = pathOf(arg.getOwner());
    path.push_back(0);
    path.push_back(arg.getArgNumber());
    return path;
  }
  Path path = pathOf(v.getDefiningOp());
  path.push_back(mlir::cast<mlir::OpResult>(v).getResultNumber());
  return path;
}

// Replaces a root buffer's contents with unknown ones, and its elements'
// lengths too when it holds slices.
void Encoder::havocArray(Value root) {
  Value any = declare(arrays_[root].getType(), "", false);
  // A public buffer has the same contents in two runs that are told the same
  // (Gen::markPublic).
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(root);
  auto made = root.getDefiningOp<RegionOp>();
  if (arg && arg.getOwner() == &fn_.getBody().front()
          ? fn_.getArgAttr(arg.getArgNumber(), "pia.public") != nullptr
          : made && made->hasAttr("pia.public"))
    bothRuns_.insert(any);
  setArray(root, any);
  if (innerLengths_.count(root))
    innerLengths_[root] = declare(innerLengths_[root].getType(), "", false);
}

// Something wrote the `len` elements from `off` of `root`, and nothing beside
// them.
void Encoder::forgetRange(Value root, Value off, Value len) {
  // Through a face, or into bytes that have faces, only what overlaps the
  // bytes written is forgotten (ADR 0130).
  Value bytes = root;
  if (auto f = faces_.find(root); f != faces_.end()) {
    bytes = f->second.bytes;
    unsigned k = f->second.size;
    if (k > 1)
      len = bvBin("mul", len, bv(k));
  }
  bool faced = bytes != root || facesOfBytes_.count(root);
  preciseWrite_ = faced;
  setArray(root, writtenThrough(arrays_[root], off, len));
  preciseWrite_ = false;
  if (faced)
    forgetOverlapRange(bytes, root, off, len);
  if (innerLengths_.count(root))
    innerLengths_[root] = declare(innerLengths_[root].getType(), "", false);
}

// The slice a `cast` view was made from: genCast marks the view
// `pia.within` and builds its address from the slice's.
Value Encoder::castSource(Value v) {
  auto view = v.getDefiningOp<ViewOp>();
  if (!view || !view->hasAttr("pia.within"))
    return {};
  auto from = view.getAddress().getDefiningOp<FromIndexOp>();
  auto at = from ? from.getInput().getDefiningOp<AddressOp>() : AddressOp();
  return at ? at.getSlice() : Value();
}

// The face a view reads, or null. Only a view of plain elements of a
// byte buffer has one: a view filled with a default (bool, a ranged
// integer) or of leases, and one of a buffer of wider elements, stays a
// buffer of its own, which writes on either side forget.
Value Encoder::faceKey(Value view) {
  auto v = view.getDefiningOp<ViewOp>();
  if (!v || v->hasAttr("pia.fill") || holdsSlices(v.getType()))
    return {};
  Value src = castSource(view);
  if (!src)
    return {};
  Value bytes = rootBuf(src);
  if (cur_)
    if (auto a = cur_->alias.find(bytes); a != cur_->alias.end())
      bytes = a->second.first;
  // Bytes that a contract says are lent are a buffer like any other (ADR 0148).
  if (auto of = bytes.getDefiningOp<ViewOp>(); of && !of->hasAttr("pia.lent"))
    return {};
  // Integers are wide bit-vectors in the solver, so sizes come from the
  // Pia types: bytes are 8-bit integers.
  auto bytesOf = [](Type t) -> unsigned {
    if (auto i = mlir::dyn_cast<IntType>(t))
      return i.getStorageWidth() / 8;
    if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
      return f.getWidth() / 8;
    return 0;
  };
  Type from;
  if (auto s = mlir::dyn_cast<SliceType>(bytes.getType()))
    from = s.getElementType();
  else if (auto a = mlir::dyn_cast<ArrayType>(bytes.getType()))
    from = a.getElementType();
  if (!from || !mlir::isa<IntType>(from) || bytesOf(from) != 1)
    return {};
  Type elem = mlir::cast<SliceType>(v.getType()).getElementType();
  unsigned size = bytesOf(elem);
  if (elem == from || (size != 1 && size != 2 && size != 4 && size != 8))
    return {};
  auto k =
      std::make_pair(bytes.getAsOpaquePointer(), elem.getAsOpaquePointer());
  auto it = faceKeyOf_.find(k);
  if (it != faceKeyOf_.end())
    return it->second;
  OpBuilder ob(ctx_);
  ob.setInsertionPointToEnd(&faceKeys_);
#if LLVM_VERSION_MAJOR >= 21
  Value key =
      mlir::UnrealizedConversionCastOp::create(
          ob, view.getLoc(), mlir::TypeRange{v.getType()}, mlir::ValueRange{})
          .getResult(0);
#else
  Value key =
      ob.create<mlir::UnrealizedConversionCastOp>(
            view.getLoc(), mlir::TypeRange{v.getType()}, mlir::ValueRange{})
          .getResult(0);
#endif
  faceKeyOf_[k] = key;
  faces_[key] = {bytes, size};
  facesOfBytes_[bytes].push_back(key);
  return key;
}

// A face's array where a demand first reads it: the walk's, which a face
// created now joins, unless the demand reads memory before a call.
Value Encoder::faceArray(Value key, Type sort) {
  if (!cur_ || cur_->before)
    return declare(sort, "", false);
  if (Value a = arrays_.lookup(key))
    return a;
  return arrays_[key] = newFace(key, sort);
}

// A face the walk meets for the first time. It is what the bytes held on
// entry too, for `old`, if nothing has written them since; otherwise
// what it held then is unknown.
Value Encoder::newFace(Value key, Type sort) {
  Value fresh = declare(sort, "", false);
  Value bytes = faces_.lookup(key).bytes;
  Value then = bytes ? entryArrays_.lookup(bytes) : Value();
  if (then && !entryArrays_.count(key))
    entryArrays_[key] =
        then == arrays_.lookup(bytes) ? fresh : declare(sort, "", false);
  return fresh;
}

// Where a byte buffer passed to a call lies, for the callee's alias: its
// byte root and the argument's first byte there, or null when it is not
// plain bytes of a known root.
std::pair<Value, Value> Encoder::bytesAt(Value actual,
                                         llvm::DenseMap<Value, Value> &views) {
  auto bytesType = [](Type t) {
    Type e;
    if (auto sl = mlir::dyn_cast<SliceType>(t))
      e = sl.getElementType();
    else if (auto a = mlir::dyn_cast<ArrayType>(t))
      e = a.getElementType();
    auto i = mlir::dyn_cast_or_null<IntType>(e);
    return i && i.getStorageWidth() == 8;
  };
  if (!bytesType(actual.getType()))
    return {};
  actual = same(actual);
  Value root = rootBuf(actual);
  if (root.getDefiningOp<ViewOp>() || faceKey(root))
    return {};
  Value off = bv(0);
  if (actual != root) {
    off = views.lookup(actual);
    if (!off)
      off = views_.lookup(actual);
    if (!off)
      return {};
  }
  if (cur_)
    if (auto a = cur_->alias.find(root); a != cur_->alias.end())
      return {a->second.first, bvBin("add", a->second.second, off)};
  return {root, off};
}

// rootBuffer, through an `if` both of whose branches yield the same
// buffer, such as a record's slice field when the `if` set another field
// (ScalarizeRecords yields every field).
Value Encoder::rootBuf(Value b) {
  for (;;) {
    b = rootBuffer(b);
    auto it = sameAs_.find(b);
    if (it == sameAs_.end())
      return b;
    b = it->second;
  }
}

// The buffer an `if` result stands for, or the value itself.
Value Encoder::same(Value v) {
  for (auto it = sameAs_.find(v); it != sameAs_.end(); it = sameAs_.find(v))
    v = it->second;
  return v;
}

// The root whose array holds a buffer's elements: rootBuffer, or the
// face a cast view reads.
Value Encoder::rootOf(Value buffer) {
  if (cur_)
    if (Value key = cur_->faced.lookup(buffer))
      return key;
  if (Value key = walkFaced_.lookup(buffer))
    return key;
  Value r = rootBuf(buffer);
  if (Value key = faceKey(r))
    return key;
  return r;
}

// How far apart a buffer's elements are in its root: a face's element
// size, else 1.
unsigned Encoder::strideOf(Value buffer) {
  auto it = faces_.find(rootOf(buffer));
  return it == faces_.end() ? 1 : it->second.size;
}

// A byte buffer's address modulo 8: the cast's run-time check gives a
// non-empty view only on aligned bytes, so two views of one face start
// a whole number of elements apart and never overlap in part.
Value Encoder::alignOf(Value bytes) {
  Value &a = align_[bytes];
  if (!a)
    a = declare(bvType(), "", false);
  return a;
}

// Whether a contract or the body of `f` asks where a buffer starts.
bool Encoder::asksWhere(mlir::func::FuncOp f) {
  return f
      .walk([](AddressOp a) {
        return a->hasAttr("pia.bytes") ? mlir::WalkResult::interrupt()
                                       : mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

// The buffers that one whose address `f` asks for may be a part of, and what
// `f` returns. A call says where an argument starts only for a parameter among
// them: a module's state that is passed along would get an address that nothing
// reads.
llvm::DenseSet<Value> Encoder::placesAsked(mlir::func::FuncOp f) {
  llvm::DenseSet<Value> seen;
  llvm::SmallVector<Value> todo;
  const auto follow = [&](mlir::ValueRange from) {
    for (Value v : from)
      if (mlir::isa<SliceType, ArrayType>(v.getType()) && seen.insert(v).second)
        todo.push_back(v);
  };
  f.walk([&](AddressOp a) {
    if (a->hasAttr("pia.bytes"))
      follow(a->getOperands());
  });
  while (!todo.empty()) {
    Value v = todo.pop_back_val();
    mlir::Operation *by = v.getDefiningOp();
    // What a region's argument is comes from the operation around it.
    if (!by && v.getParentRegion() != &f.getBody())
      by = v.getParentRegion()->getParentOp();
    // A slice kept in a buffer starts where it did, wherever that buffer is,
    // and what a call gives is a buffer of its own here (startOf).
    if (!by || mlir::isa<LoadOp, mlir::func::CallOp>(by))
      continue;
    follow(by->getOperands());
    for (mlir::Region &in : by->getRegions())
      for (mlir::Block &block : in)
        follow(block.back().getOperands());
  }
  // A parameter returned as it is starts where the argument does.
  f.walk([&](mlir::func::ReturnOp r) {
    seen.insert(r.operand_begin(), r.operand_end());
  });
  return seen;
}

// The address of a buffer's first element. One of a callee is where the call's
// own is (Demand::place), and an unknown number, new each time, where the call
// does not say.
Value Encoder::startOf(Value buffer, llvm::DenseMap<Value, Value> &views) {
  Type t = buffer.getType();
  Type e = mlir::isa<SliceType>(t) ? mlir::cast<SliceType>(t).getElementType()
                                   : mlir::cast<ArrayType>(t).getElementType();
  buffer = same(buffer);
  if (cur_)
    if (auto at = cur_->place.find(buffer); at != cur_->place.end())
      return at->second;
  Value root = rootBuf(buffer);
  Value off = elementIndex(buffer, bv(0), views);
  // Where a part of a buffer is that holds more than numbers is unknown.
  uint64_t size = 0;
  if (auto i = mlir::dyn_cast<IntType>(e))
    size = llvm::PowerOf2Ceil(std::max(1u, (i.getStorageWidth() + 7) / 8));
  else if (auto x = mlir::dyn_cast<mlir::FloatType>(e))
    size = x.getWidth() / 8;
  if (faceKey(buffer) || (buffer != root && (!off || size == 0)))
    return declare(bvType(), "", false);
  Value start;
  if (cur_)
    if (auto at = cur_->place.find(root); at != cur_->place.end())
      start = at->second;
  if (!start) {
    mlir::Region *in = root.getParentRegion();
    auto f = in->getParentOfType<mlir::func::FuncOp>();
    start = f == fn_ ? alignOf(root) : declare(bvType(), "", false);
    // An address is a `usize`, which its remainders rest on. That is no promise
    // of a call that asks where an argument starts.
    if (f == fn_ && quantifierDepth_ == 0 && placed_.insert(root).second) {
      Operation *range = assertTerm(inRange(start, indexRange()));
      if (mlir::isa_and_nonnull<mlir::func::CallOp>(step_))
        steps_.erase(range);
    }
  }
  if (buffer == root)
    return start;
  return bvBin("add", start, size == 1 ? off : bvBin("mul", off, bv(size)));
}

// `at`, rounded down to an element of a face of `size`-byte elements.
Value Encoder::faceElementAt(Value bytes, unsigned size, Value at) {
  if (size == 1)
    return at;
  Value mis = bvBin("and", bvBin("add", alignOf(bytes), at), bv(size - 1));
  return bvBin("sub", at, mis);
}

void Encoder::forgetCell(Value root, Value at) {
  Value arr = arrays_.lookup(root);
  if (!arr)
    return;
  auto t = mlir::cast<mlir::smt::ArrayType>(arr.getType());
  arrays_[root] = create<mlir::smt::ArrayStoreOp>(
      t, arr, at, declare(t.getRangeType(), "", false));
}

// An element of `size` bytes at byte `at` of `bytes` was just written
// through `written` (a face, or the bytes themselves): what the bytes and
// every other face held there is unknown now.
void Encoder::forgetOverlap(Value bytes, Value written, Value at,
                            unsigned size) {
  if (written != bytes)
    for (unsigned j = 0; j < size; ++j)
      forgetCell(bytes, bvBin("add", at, bv(j)));
  for (Value key : facesOfBytes_.lookup(bytes)) {
    if (key == written || !arrays_.count(key))
      continue;
    unsigned k = faces_[key].size;
    Value first = faceElementAt(bytes, k, at);
    for (unsigned j = 0; j * k < size || j == 0; ++j)
      forgetCell(key, bvBin("add", first, bv(j * k)));
    aliasWritten(key);
  }
  if (written != bytes)
    aliasWritten(bytes);
}

// The bytes [lo, lo + n) of `bytes` were written through `written`, a
// face or the bytes: every other one is unknown over them.
void Encoder::forgetOverlapRange(Value bytes, Value written, Value lo,
                                 Value n) {
  if (written != bytes && arrays_.count(bytes))
    arrays_[bytes] = writtenThrough(arrays_[bytes], lo, n);
  for (Value key : facesOfBytes_.lookup(bytes)) {
    if (key == written || !arrays_.count(key))
      continue;
    unsigned k = faces_[key].size;
    arrays_[key] = writtenThrough(arrays_[key], bvBin("sub", lo, bv(k - 1)),
                                  bvBin("add", n, bv(k - 1)));
    aliasWritten(key);
  }
  if (written != bytes)
    aliasWritten(bytes);
}

// `root` changed in a way that does not say where: a byte buffer's faces,
// or a face's bytes and sibling faces, are unknown.
void Encoder::forgetFacesOf(Value root) {
  if (forgettingFaces_)
    return;
  forgettingFaces_ = true;
  Value bytes = root;
  if (auto it = faces_.find(root); it != faces_.end())
    bytes = it->second.bytes;
  if (bytes != root && arrays_.count(bytes))
    arrays_[bytes] = declare(arrays_[bytes].getType(), "", false);
  for (Value key : facesOfBytes_.lookup(bytes))
    if (key != root && arrays_.count(key))
      arrays_[key] = declare(arrays_[key].getType(), "", false);
  // The aliases of each, read again now that all are up to date.
  if (bytes != root)
    refreshAliases(bytes, root);
  for (Value key : facesOfBytes_.lookup(bytes))
    if (key != root)
      refreshAliases(key, root);
  forgettingFaces_ = false;
}

} // namespace pia::verify
