// Encoder's methods for who may hold memory (ADR 0141, section 2). IRGen's walk
// numbers what may have given a piece of memory to another holder; here each is
// a boolean on its path, and `writable x` says that none of them did.
#include "verify/Encoder.h"

namespace pia::verify {

// That none of `events` holds the memory, or none may write it with `toWrite`.
// Null where one of them is not known.
Value Encoder::nobody(mlir::ArrayAttr events, bool toWrite) {
  if (!events)
    return {};
  Value out;
  for (auto event : events.getAsRange<mlir::IntegerAttr>()) {
    auto it = holders_.find(event.getInt());
    if (it == holders_.end())
      return {};
    Value none = notOf(toWrite ? it->second.toWrite : it->second.any);
    out = out ? andOf(out, none) : none;
  }
  return out ? out : boolConst(true);
}

// `writable x` where the walk stands (`stepped`), at an edge of a loop whose
// invariant it is in, or in the contract of the call being encoded. An unknown
// boolean where nothing more is known: neither it nor its opposite is proved.
Value Encoder::writableTerm(contract::WritableOp w, bool stepped,
                            bool afterCall) {
  Value known;
  bool toWrite = w.getReadable();
  auto event = w->getAttrOfType<mlir::IntegerAttr>("pia.event");
  if (stepped || edge_ == Edge::Exit) {
    if (event || !stepped) {
      // Of any round, or of the last: the invariant says what it does of this
      // one, and what comes after asks about it.
      Value here = declare(boolType(), "", false);
      if (event)
        holders_[event.getInt()] = {notOf(here), notOf(here)};
      return here;
    }
    known = nobody(w->getAttrOfType<mlir::ArrayAttr>("pia.held"), toWrite);
  } else if (edge_ != Edge::None) {
    known = nobody(w->getAttrOfType<mlir::ArrayAttr>(
                       edge_ == Edge::Entry ? "pia.entry" : "pia.after"),
                   toWrite);
  } else if (auto param = w->getAttrOfType<mlir::StringAttr>("pia.param");
             param && askedOf_) {
    auto of = [&](llvm::StringRef attr, const std::string &name) {
      auto all = askedOf_->getAttrOfType<mlir::DictionaryAttr>(attr);
      return all ? all.getAs<mlir::ArrayAttr>(name) : mlir::ArrayAttr();
    };
    known = afterCall ? nobody(of("pia.keeps", param.str()), toWrite)
                      : nobody(of("pia.asked",
                                  cat(param.str(), toWrite ? " readable" : "")),
                               toWrite);
  }
  return known ? known : declare(boolType(), "", false);
}

// The arguments that `call` may keep are held from here on if it did.
void Encoder::noteHolders(mlir::func::CallOp call) {
  auto keeps = call->getAttrOfType<mlir::DictionaryAttr>("pia.keeps");
  if (!keeps)
    return;
  Value path = pathCondition();
  for (mlir::NamedAttribute param : keeps)
    for (auto event : mlir::cast<mlir::ArrayAttr>(param.getValue())
                          .getAsRange<mlir::IntegerAttr>()) {
      Value any = andOf(path, declare(boolType(), "", false));
      holders_[event.getInt()] = {any,
                                  andOf(any, declare(boolType(), "", false))};
    }
}

} // namespace pia::verify
