---
name: pia-porting
description: Port code from C, C++, Rust, OCaml, Zig or Go to Pia with a feature map - what each construct becomes, what has no equivalent, and the traps each source language sets. Use when translating code or an idiom into Pia, or explaining Pia to someone who knows another language.
---

# Porting to Pia

Three things are different from every language you are porting from, and they decide most of the port:

1. **Everything that can go wrong is a goal.** Overflow, an index out of bounds, a division by zero, a narrowing conversion and a precondition at a call are proved before the program compiles, instead of being undefined, wrapping, panicking or raising at run time. A port that compiles cannot do any of them.
2. **Facts live in types.** Where the original checks or comments a bound, Pia states it once, in a range type (`int{0..99}`) or a contract, and callers prove it.
3. **Less is allowed.** There is no shadowing, no null, no exceptions, no garbage collector and no implicit truncation. Each has a Pia form below.

Port one function at a time, callee first, and read each failed goal as a question about the original: `pia-proof-debugging` shows how to tell a porting artifact from a real bug. `pia-language` has the syntax, and [docs/comparison.md](../../docs/comparison.md) compares Pia with other verified languages.

## The feature map

| Concept | Pia | C / C++ | Rust | OCaml | Zig |
| --- | --- | --- | --- | --- | --- |
| binding | `let x = e in`, `let x : mutable t = e`, `x <- e` | `const auto x`, `T x; x = e` | `let`, `let mut` | `let ... in`, `ref` | `const`, `var` |
| function | `let f (a : t) : r = e` | `r f(t a)` | `fn f(a: T) -> R` | `let f a = e` | `fn f(a: T) R` |
| shadowing | **none**, of locals, parameters, functions or builtins: `x'` | inner scopes | `let x = x + 1` | everywhere | none |
| integers | `u8`…`u64`, `i8`…`i64`, `usize`, `isize`, all bounded | UB on signed overflow, unsigned wraps | panics in debug, wraps in release | 63-bit, wraps | illegal behaviour |
| a bounded value | `int{0..99}`, `[int{0..15}]` | a comment | a newtype with a check | a private type | `u7`, a check |
| type alias | `let byte = u8` | `using byte = uint8_t` | `type Byte = u8` | `type byte = int` | `const Byte = u8` |
| alias template / generic type alias | `let same (t : type) = pair t t`, `let ring (n : usize) = [u8; n]` | `template <class T> using same = pair<T, T>` | `type Same<T> = Pair<T, T>` | `type 'a same = ('a, 'a) pair` | `fn Same(comptime T: type) type { return Pair(T, T); }` |
| distinct type (newtype) | `let length = type u32`; `length 5` wraps, `u32 l` unwraps, no implicit conversion; operators from `@derive(ord, add, scale)`, `@derive(hash)` and `@derive(json)` from their modules | `enum class`, a one-field struct | `struct Length(u32)` | a private type | `enum(u32)` |
| wraparound | `@overflow(wrap)` after the result type | unsigned arithmetic | `wrapping_add`, `Wrapping<T>` | the default | `+%` |
| saturation | `+\|`, `-\|`, or `@overflow(saturate)` | by hand | `saturating_add` | by hand | `+\|` |
| checked arithmetic | a `requires`, a guard, or a `result` | `__builtin_add_overflow` | `checked_add` | by hand | `@addWithOverflow` |
| type bounds | `max u32`, `min i64` | `UINT32_MAX`, `numeric_limits` | `u32::MAX` | `max_int` | `maxInt(u32)` |
| digit groups | `100'000`, `0xFFFF_FFFF` | `100'000` (C++14) | `100_000` | `100_000` | `100_000` |
| conversions | widening is implicit; narrowing (`let y : u8 = x`) is a goal | implicit truncation | `as` truncates, `try_into` | `Int32.of_int` | `@intCast` |
| arrays, slices | `[t; n]`, `[t]`, `xs.[i]` (a goal), `xs.[a .. b]` (a view) | `T a[n]`, `T* p, size_t n`, `std::span` | `[T; N]`, `&[T]` (panics) | `array`, `.(i)` (raises) | `[N]T`, `[]T` |
| string literals | `"text"`, a `[u8]` of UTF-8 bytes with no NUL; write `"text\0"` for C | `"text"`, NUL added | `b"text"`, `"text"` | `"text"` | `"text"` |
| raw strings | `R"(\d+)"`, `R"re(...)re"` | the same | `r"\d+"`, `r#"..."#` | `{\|\d+\|}` | lines that start with `\\` |
| text known while compiling | a parameter `(s : literal)`; `"a" ++ "b"` joins | `consteval`, `"a" "b"` | `&'static str` by habit, `concat!` | none, `^` at run time | `comptime s: []const u8`, `"a" ++ "b"` |
| records | `type { a : t; b : u }` | `struct` | `struct` | record | `struct` |
| tuples, multiple returns | `(a, b)` of type `(t, u)`, `t.0`; return several values as a tuple, naming them for contracts with `: (q : u32, r : u32)`; take one apart with `let q, r = f x in` or `match t with \| (0, _) -> ...`; `let e, found = f x ? in` after `?`; `let moved buf, n = p`, `let { borrowed name; inout age; _ } = person` take parts out or refer to them in place; a parameter `((x, y) : (u32, u32))` and `for k, v in m` take apart the same way | `std::pair`, `std::tuple`, structured bindings, out-parameters | tuples, `let (a, b) =` | tuples, `let a, b =` | anonymous structs, multiple returns |
| variants | `type \| A \| B of t` (one payload; a record for more) | tagged `union`, `std::variant` | `enum` | variant | `union(enum)` |
| match | `match e with \| A -> ...`, exhaustive, no unreachable arms | `switch` | `match` | `match` | `switch` |
| write inside a variant | `match o.g with \| Some (inout g) -> ... \| None -> ...`, in place, the tag kept | `if (auto *g = std::get_if<T>(&o.g))` | `if let Some(g) = &mut o.g` | `match` and rebuild | `if (o.g) \|*g\|` |
| no value | a variant: `type \| Missing \| At of usize`; `Pia.Core.Option` | `nullptr`, `std::optional` | `Option<T>` | `option` | `?T` |
| errors | closed variants in `result t e`, `e?`, `handle`, `a \| b` sets | `errno`, exceptions, `std::expected` | `Result`, `?` | `result`, exceptions | `!T`, `try`, `catch` |
| cleanup | `defer e`, at every exit, before an error leaves; a `drop (x : moved t) : unit`, or `@derive(drop)`, for a type that owns something; `defer? e` for cleanup that can fail, such as `close` | destructors, `goto out` | `Drop` | `Fun.protect` | `defer`, `errdefer` |
| ownership | `borrowed` / `moved`, `in` / `out` / `inout`, `fixed` / `mutable` | `const T&`, `T&`, `T&&` | `&T`, `&mut T`, moves | none | pointers |
| generics | `(t : type where Ord t)`, deduced at calls | templates | generics | polymorphism, functors | `comptime T: type` |
| value parameters | `let block = let (t : type) (n : usize) => type ...`, `block u8 4`; `(b : block t n)` deduces `n` | `template <size_t N>` | const generics `<const N: usize>` | none | `comptime n: usize` |
| interfaces | concepts with laws, proved per type | C++20 concepts (no laws) | traits | module signatures | duck-typed `comptime` |
| metaprograms | `let meta`, quotes and splices, `@derive(eq)` | macros, templates, `constexpr` | `macro_rules!`, proc macros | ppx | `comptime` |
| closures | `let [x] (a : t) => e`, captures listed | `[x](T a) { }` | `move \|a\| e` | `fun a -> e` | none |
| function pointers | `let h : u8 -> u8 = succ`, a reference with the arrow's contract (no `&`); `let h : mutable (u8 -> u8) = succ` and `h <- twice` to rebind; a table is a buffer of records with an arrow field, `t.[i].f y`; a nullable pointer is `option (u8 -> u8)`, or `option op` with `let op = type (x : u8) -> u8 requires ...` for one with a contract; a C callback is an `extern` taking or returning such a distinct arrow type, which C sees as a function pointer; a `qsort` comparator is `type (a : [i32; 1]) -> (b : [i32; 1]) -> i32` | `T (*h)(U) = succ` | `let h: fn(u8) -> u8 = succ` | `let h = succ` | `const h: *const fn (u8) u8 = succ` |
| non-owning callable (`function_ref`, `&dyn Fn`) | `(f : borrowed op)` or `(f : borrowed (u8 -> u8))`: one instance, two words (code, closure address), takes a function, a stored reference, or a lambda that captures, even one that writes its captures; only for the call, never stored | `function_ref<int(int)> f` (C++26) | `f: &dyn Fn(u8) -> u8` | a closure argument | `f: anytype` with a context pointer |
| modules | one per file; `interface I = sig ... end`; `import M.I` | headers, C++20 modules | `mod`, `pub`, `use` | `.mli` | `@import`, `pub` |
| globals, static locals, static pools | module state `let n : mutable u32 invariant n <= 100 = 0`, or a static `let node.count : mutable u32 = 0`; one per instance for a generic type; `@per_thread` for one per thread, `@locked` for one behind its own lock, and `let hits : atomic u64 = atomic_new 0` for an atomic one; `@init` for values computed at start; containers' `empty<t>` and `Pia.Mem.Box.make` use each type's default heap, a static | globals, `static` locals, `static` members, per-class pools | `static`, `thread_local!`, `OnceLock` | top-level `ref` | `var` at container level |
| memory | explicit allocators, every allocation fallible, `box t` | `malloc`, `new` | `Box`, infallible by default | GC | explicit allocators |
| sorted maps and sets | `Pia.Mem.Map`'s `flat_map k v ka va r` and `flat_set k ka r` (a `Freeing` allocator per buffer, taken once by `with_capacity`; `free` or `reclaim` gives the buffers back), `insert` returns `result (spot, bool) oom`, the key's spot and whether it was new, keys compared by equivalence under `Ord`; code over any map takes `(c : type where Map c k v)`. `Pia.Mem.BtreeMap`'s `btree_map k v ka va ua za ba r` and `btree_set k ka ua za ba r` are the B-tree (an allocator per pool element type), with `insert` (whose spot `e <- w` writes, with no second search), `erase` (which borrows from or merges with a sibling node), `next`, `prev`, `first` and `last`, each an `option k`, `m.[lo .. hi] ~> d` (moves a key range into `d` with no allocation, after `reserve d (count m lo hi) ?`; `splice m.[lo .. hi] d ?` reserves and moves in one fallible call, like `extract` then `insert` for each key), and `keys_in m lo hi dst` (the keys of [lo, hi) into a buffer, like copying `[lower_bound(lo), lower_bound(hi))`), and `for e in m.[lo .. hi]` walks that range in place (Rust's `m.range(lo..hi)`); `for x in a & b` (and `-`, `|`, `^`) walks two B+ sets (or maps, by key, with b's values) merged in key order, like `std::set_intersection` with no output buffer, and `extend s (a | b) ?` builds one into a set or map; splice is next (ADR 0105) | `std::flat_map`, `std::map`, `std::set` | `BTreeMap`, `BTreeSet` | `Map.Make` | `std.ArrayHashMap`, sorted slices |
| hash maps and sets | `Pia.Mem.HashMap`'s `flat_hash_map k v ka va ga r` and `flat_hash_set k ka ga r` (a `Freeing` allocator per buffer, one for the tag bytes, by default a `Pia.Mem.Heap.typed`, taken by move at construction; `free m` gives the buffers back), keys compared by `same` under `Hash`; the key type needs `Hash` (`@derive(hash)` on a distinct type). `m.[k]` reads and `m.[k] <- v` writes a key proved present, and `let r = m.[k]` is a reference to the value (C++'s `auto &r = m.at(k)`, Rust's `get_mut`), with nothing that moves entries allowed while it is live; `let e = entry m k ?` then `e <- v` is C++'s `try_emplace`/`m[k] = v` and Rust's `entry(k).or_insert`, with `e.found` for Rust's `Occupied`/`Vacant`, and `let e, inserted = insert m k v ?` is C++'s `auto [it, inserted] = m.try_emplace(k, v)`; `retain m f` is Rust's `retain` and C++'s `erase_if`, `extend m src ?` Rust's `extend` and C++'s `insert(first, last)`; `for x in a & b` (`-`, `|`, `^`) is Rust's `a.intersection(&b)` (`difference`, `union`, `symmetric_difference`) and C++'s `std::set_intersection` with no output buffer, and `extend s (a | b) ?` collects one; a set's elements are read-only. `Pia.Mem.SparseHash`'s `flat_sparse_hash_map k v ka va wa ua ca r` and `flat_sparse_hash_set k ka va wa ua ca r` keep a bitmap per 64 slots and the full slots in a block of a slab the map owns, all from five allocators taken once by `with_capacity` (`let e = entry m k ?` and `e <- v`, `let e, inserted = insert m k v ?`, `free m` at the end). `Pia.Mem.NodeHash`'s `hash_map k v ka va ia ga r` and `hash_set k ka ia ga r` are the node tables, `std::unordered_map`'s layout: entries never move, the table holds their ids, and four allocators (keys, values, `u32` ids, tags) are taken once by `with_capacity`; node sparse tables are designed (ADR 0092) | `std::unordered_map`, `std::unordered_set`, `absl::flat_hash_map`, `google::sparse_hash_map` | `HashMap`, `HashSet` | `Hashtbl` | `std.HashMap`, `std.AutoHashMap` |
| floats | `f32`, `f64`, strict IEEE 754; `0.5f32`, or `0.5` where a float is expected; `f32 n`, `i32 x` (a goal: not NaN, in range), `to_bits x`, `from_bits u`; `sqrtf` and `sqrt` are `Pia.Math.sqrt`, overloaded on `f32` and `f64` | `float`, `double`, with `-ffp-contract=off`; a loop built with `-ffast-math` or `#pragma clang fp reassociate(on) contract(fast)` is `@fp(reassoc, contract)` on the function, or a licensed type `type f32 @fp(reassoc, contract)` | `f32`, `f64` | `float` (64-bit) | `f32`, `f64` |
| maths (`<cmath>`, libm) | `Pia.Math`'s `sqrt` (correctly rounded, the hardware instruction), `Pia.Float.Exp`'s `exp` for `x <= 0`, `Pia.Float.Trig`'s `sin` and `cos` for `\|x\| <= 65536`, each proved within 1e-7 of Mathlib's real function; never an `extern` to libm, which Pia does not trust; for `exp` of a positive `x`, scale first (softmax subtracts the maximum) | `sqrtf`, `expf`, `sinf` | `f32::sqrt`, `exp`, `sin` | `sqrt`, `exp` | `@sqrt`, `@exp` |
| `main` | `let main (args : [[u8]]) : u8`, the arguments as bytes and the exit status; `(env : [[u8]])` after `args` for the environment | `int main(int argc, char **argv)` | `fn main`, `std::env::args`, `ExitCode` | `Sys.argv`, `exit` | `pub fn main`, `std.process.args` |
| C calls | `let f (x : i32) : i32 ensures ... = extern "f"`; `unsafe f x` if uncontracted; a `T *` C writes one value through is `(x : inout mutable t)`, or `out` | native | `extern "C"`, `unsafe` | `external` | `extern` |
| assertions | `assert p`, proved, never run | `assert` at run time | `assert!` | `assert` | `std.debug.assert` |
| loops | `for i in 0 .. n` (half open) with `invariant`; `while` with `decreases`; `for e in m` walks a container (range-for, `for (k, v) in &m`) | `for` | `for i in 0..n` | `for i = 0 to n - 1` (inclusive) | `for (0..n) \|i\|` |
| complexity | `costs iterations <= len xs`, `costs less <= len xs` for a comparison function, a function parameter or a concept's `less`, proved (ADR 0062) | a comment | a comment | a comment | a comment |
| theorems Z3 cannot prove | `let lemma l ... = by lean T`, proved in Lean 4 (ADR 0061, `pia-lean`) | none | none (Verus, Kani outside the language) | none (Coq outside the language) | none |
| generators, iterators | `let f (n : u32) : gen u64 = ... yield e ...`, walked by `for x in f n` and pipelines; no allocation, and a contract on the whole sequence | `std::generator` (allocates its frame), range adaptors | `impl Iterator`, `gen` blocks | `Seq.t` | a struct with `next` |
| `async` functions | `let f (n : u32) : u32 @suspends = ... wait (g n) ...`: proved as a call, one frame that never allocates; `Pia.Task`'s `run`, `spawn` and `join` run tasks on one thread, `Pia.Task.Fibre` runs green threads (a stack each, sized by proof) in the same queue, and `Pia.Task.Crew` runs green threads on several OS threads | `co_await` (allocates its frame) | `async fn`, `.await` | Lwt, effects | goroutines (a stack each) |
| channels | `Pia.Chan.make<t> n` gives `{ tx; rx }` with room for `n`; `wait (send tx x)`, `wait (recv rx)`, `clone tx`, `close`, and `wait (select a b)` for whichever of two has a value; none is unbounded | a queue with a mutex and a condition variable | `tokio::sync::mpsc::channel` | `Lwt_stream` | `make(chan T, n)`, `<-` |
| a mutex | `Pia.Sync.mutex_of x` owns `x`; `wait (lock m f)` runs `f` on it; `rwlock_of`, `read`, `write`; no guard object to keep | `std::mutex`, `std::shared_mutex` | `tokio::sync::Mutex<T>`, `RwLock<T>` | `Lwt_mutex` | `sync.Mutex` |
| a lock of your own from atomics, a ticket lock | `Pia.Sync.Handover`: a `desk` hands data on by number (`draw`, `stay`, `take_turn`, `end_turn`), a `slot` to who comes first (`take`, `put`), a `board` to many readers at once; proved for any number of threads, with no invariant to write | `std::atomic` with `alignas` storage | `AtomicU64` with `UnsafeCell` | | |
| a spin lock, a lock hierarchy | `Pia.Sync.Spin.spin_of<@level(1)> x`, then `lock m f`, from any thread; its type is `spin_mutex t @level(1)`, and piac refuses taking a lock at or below a level already held | a spin lock, `absl` lock-order annotations | `spin::Mutex<T>` | | |
| condition variables, semaphores, one-shot channels | `Pia.Sync.Signal`: `event` with `set` and `wait (until e)`, `semaphore` with `wait (acquire s)` and `release p`, `barrier`; `Pia.Sync.Promise`: a `promise` that has to be kept and its `future`, and `once` | `std::condition_variable`, `std::counting_semaphore`, `std::promise`, `std::call_once` | `Notify`, `Semaphore`, `oneshot`, `OnceCell` | `Lwt_condition`, `Lwt.wait` | `sync.Cond`, `sync.Once` |
| parallel loops | `spread i in 0 .. n do ... done`, proved race-free; `@place(gpu)` on a Mac's GPU | OpenMP | rayon | domains | threads |
| reading and writing files in a task | `Pia.Io.Files`: `wait (write_part p m buf)` and `wait (read_part p m buf)`, on a pool `p`, for a `part` `m` of the file; each gives `m` back | a thread pool, `io_uring` | `tokio::fs` | `Lwt_unix` | `os.File` |
| one file written by several threads | `Pia.Sys.Parts`: `whole f`, then `places p` and `write_at` in a `spread`, or `split` and `join`; the writes are proved apart | `pwrite` | `FileExt::write_at` | — | `pwriteAll` |
| scoped threads, task groups, nurseries | `Pia.Task.Scope`: `make ()`, `start s (g a)` in a loop, `wait (close s)`; the scope is `@linear`, so no path forgets it, and tasks may borrow from their parent. On several OS threads: `Pia.Task.Crew.Frames.Scope`, with `make_bounded n` for at most `n` at a time. `make_in` gives the tasks' memory from an allocator | `std::jthread`s in a scope | `thread::scope`, `JoinSet` | Eio switches | `sync.WaitGroup`, `errgroup` |
| sleeping without blocking the thread | `Pia.Io`: `open_io ()` once for the thread, `wait (sleep l ns)` in a task, `close_io l` at the end; the loop is `@linear` and stays lent while a task sleeps in it | Asio's `steady_timer` | `tokio::time::sleep` | `Eio.Time.sleep` | `time.Sleep` |
| TCP connections, one task each | `Pia.Io`: `listen l at 128`, `wait (accept l k)`, `wait (connect l at)`, then `wait (read s buf)` (0 at the end) and `wait (write_all s buf)`; each stream is `@linear`, ended with `Pia.Io.close s`; its buffer comes from a heap, since a task's own array cannot cross a `wait` | Asio's `ip::tcp::socket` | `tokio::net::TcpStream` | `Eio.Net` | `net.Conn` |
| a deadline on a connection | `Pia.Io.limit_to s ns` before the read or write, which fails with `Timed_out`; `connect_within l at ns`; `stop s` from another task, or `stop g` for a `group` that streams `enter` | `steady_timer` and `cancel` | `tokio::time::timeout` | `Eio.Time.with_timeout` | `SetDeadline` |
| several tasks filling one array | `start s (fill xs.[n * i .. n * i + n])` in a scope: the slices are proved apart, with no lock | raw pointers, unchecked | `chunks_mut` with `thread::scope` | `Bigarray.sub`, unchecked | `xs[lo:hi]` in goroutines, unchecked |
| OpenSSL, rustls, `crypto/tls` | `Pia.Tls` over a `Pia.Task.Crew.Io.stream`: TLS 1.3, servers and clients, ALPN ([library](../../docs/library.md#pia-tls)). No client certificates, and no trust store of the system's: a client names its authorities |
| a blocking call off the event loop | `Pia.Io.Offload`: `open_pool l 4`, then `wait (offload p (let [x] (n : u32) : t => f x))`, `close_pool p` at the end; the job may borrow but not use module state. In a crew's task, `Pia.Task.Crew.Offload`: `open_pool 4`, `offload k p (...)`, `close_pool k p` | `std::async`, `asio::thread_pool` | `tokio::task::spawn_blocking` | `Lwt_preemptive.detach` | the runtime does it |
| reductions and barriers inside a parallel loop | `sum x` and `exchange buf` (`Pia.Par`, or your own `@collective` function over `xs : [t; r]`) in a `spread` body, under conditions every iteration shares | `MPI_Allreduce`, `#pragma omp barrier`, CUDA `__syncthreads` | rayon `reduce` (outside the loop) | — | `sync.WaitGroup` per step |
| parallel reduce, `std::execution` senders and receivers | `Pia.Exec.reduce f xs cuts parts` over a `Monoid` (your `combine` and value `empty`, laws proved), equal to the sequential `fold_map`; `Sender`/`Receiver`/`Scheduler`, `connect`, `start_op`, `run`, a `@linear` receiver completed once | `std::reduce(std::execution::par, ...)`, P2300 senders (`just`, `connect`, `start`, `sync_wait`) | rayon `reduce` with an identity | domainslib `parallel_for_reduce` | `std.Thread.Pool` and a join per part |
| a sequence of GPU kernels | `for k in 0 .. n @place(gpu) do ... done`, its spreads one command buffer | CUDA streams, Metal command buffers | wgpu command encoders | — | — |
| recursive data | `let rec tree = type \| Leaf \| Node of { l : box tree; ... }` | pointers | `Box<Tree>` | `type tree = ...` | pointers |
| comments | `(* *)` nests, `\` to end of line, `(** *)` doc; `//` is **not** a comment | `//`, `/* */` | `//` | `(* *)` | `//` |

**Designed, not built yet** (piac says "not supported yet"; check [docs/status.md](../../docs/status.md) before relying on one): `dyn`, refinement types on values (`{ y : i32 | lo <= y }`; a record field's `where` is built), `vec<T, k>`, generic lambdas that capture, nested modules, amortised cost bounds (ADR 0062 step 4), `f16` and `@finite`, tiled grids with halo rows, and `@place(auto)`. Planned for a later release: splice and set operators (ADR 0105; `next`, `prev`, `first`, `last`, `keys_in` and key-range views `m.[lo .. hi]`, walked, as `Pia.Range` values or returned as `: borrowed(m) view`, and the adaptors `filter`, `map`, `take`, `drop`, `take_while`, `enumerate` and the consumer `first` are built, as is `view e`, a box over the `View` concept for a parameter, slice or field that takes any view (a C++ `any_view`, a Rust `Box<dyn Iterator>` with no allocation for a view that fits a cache line, and a fallible one from the heap for one that does not), over a key range too, and `v |> zip w`, walked and counted through View; `first` and `fold` over a zip, and `enumerate_view` as a View), and DWARF debug info (`-g`). Planned for a later release: float `linalg.generic`, `@schedule` and the `linalg` path to the GPU (ADR 0065). Built in 0.1.0, so port to them rather than around them: floats with proved error bounds, `sqrt`, `exp`, `sin` and `cos` without libm, `simd t k`, `spread` on the GPU with `@place(gpu)`, boxes over concepts, function references (C function pointers, `qsort` comparators, callbacks), recursive types, cost bounds in interfaces, and `flat_map`/`flat_set`. [docs/features.md](../../docs/features.md) lists everything built.

## From C and C++

- **Integer promotion is gone.** C widens `uint8_t` to `int` before `<<`, `+` and `*`. Pia computes at the operand's type, so `p.[0] << 24` on a `u8` fails `the shift amount is less than 8`. Bind to a wider `let` first.
- **`size_t` subtraction** (`n - k`) is a goal: it is the most common real bug a port finds. Compare against what is left (`k <= n`) before subtracting.
- **Pointer and length become a slice**, and a write-only buffer an `out mutable` slice. `len` replaces the length parameter, so the port cannot pass the wrong one.
- **Exceptions and `errno` become `result`** with a closed error variant. RAII and `goto cleanup` become `defer`. A `catch (const std::exception& e)` that must keep any dynamic type becomes one case carrying a box over a concept, `Cxx of box Exception`, whose requirements (`what`, a code) the handler calls through the box; see `tests/verify/box_error_payload.pia`.
- **A float cast is a goal.** C's `(int)x` is undefined for a NaN or an out-of-range `x`; Pia's `i32 x` is the same truncation with a goal that neither happens, so state the range (`requires -1.0 < x && x < 256.0` before `u8 x`). `(float)n` is `f32 n`, and type punning through a union or `memcpy` is `to_bits`/`from_bits`.
- **`-ffast-math` is not one switch.** Pia licenses only reassociation and FMA contraction, per function, with `@fp(reassoc, contract)`; NaNs, infinities, signed zeros and subnormals keep their IEEE meaning, so code that relied on `-ffinite-math-only` or flush-to-zero needs those cases handled. A Rust or C port whose reference output was built with fast-math matches only within a rounding bound, not bit for bit.
- **SIMD intrinsics become the scalar loop.** Port NEON or AVX intrinsics (`vfmaq_f32`, `_mm256_fmadd_ps`) as the plain loop they compute: once its bounds and overflow goals are proved, LLVM vectorises it to the same instructions (`tests/codegen/vectorise.pia`). An elementwise loop needs nothing more; a float reduction needs `@fp(reassoc, contract)`. For a fixed shape, `Pia.Simd`'s `simd f32 4` with `load`, `fma`, `store` and `sum` (ADR 0087) is the intrinsic with a proof: float lanes for rounding arithmetic and integer lanes for wrapping arithmetic (`wrap_plus`, `wrap_minus`, `wrap_times`, the meaning of `vaddq_s32`, `_mm_mullo_epi32` and the rest), widths checked against the target. `tests/std/Inputs/simd_kernels.pia` is a ported dot product (four `fma` partial sums, then a scalar tail) and clamp-and-scale. A hand-unrolled register-tile kernel (a BLAS-style `sgemm` micro-kernel) ports as `tests/codegen/tiled_matmul_simd.pia`: a metaprogram writes the tile, and the result equals the `fmaf` chain bit for bit, and the `i32` instance is proved equal to the naive triple loop.
- **`std::atomic<T>` becomes `atomic t`, and `memory_order_*` the same orders** (`atomic_load acquire c`), proved against RC11 with C++20's release sequences. A relaxed load that a later store depends on through control flow alone (load buffering, out of thin air) is allowed unless it is written `@ordered (atomic_load relaxed c)`, which costs a branch on arm64 and nothing on x86_64. The litmus battery in `tests/memory/` checks each order against x86-TSO and Armv8 too.
- **Globals and `static` locals become module state.** A global or a function's `static` local becomes a top-level `let x : mutable t invariant p = e`, private to its module, and every function that touches it proves the invariant; a `static` data member becomes a static of the type, `let node.count : mutable u32 = 0`, one per instance of a generic type. A `thread_local` is either of them marked `@per_thread`, with a constant to start from. A global with a mutex beside it becomes one state marked `@locked` (a record, when the mutex guards several), and a global `std::atomic` or `AtomicU64` becomes `let hits : atomic u64 = atomic_new 0`. An initializer that runs code becomes an initial value computed at start or an `@init`, run in a proved order with no initialization-order fiasco. A static pool, a free list or a per-class `operator new` becomes the type's default heap: `Pia.Mem.Box.make v ?` and `empty<t>` take from it, and `free` gives back (`pia-language` has the syntax).
- **Constant-time C becomes `Pia.Leak`.** `CRYPTO_memcmp` is `same_bytes`, a mask such as `-(x < y)` is `select (less x y) a b`, and a key or tag is a `[secret u8]`, on which a branch or a table lookup is a type error. `reveal` is the only way out, and the function that calls it says what it lets out with `tells`, such as `tells forall (i in 0 .. 16). tag.[i] = want.[i].raw`, or `tells [m.[i].raw ^ ks.[i].raw for i < len m]` for a ciphertext; piac proves it tells no more. piac checks the compiled code for a branch, an address, a division or an unmeasured instruction (floats are) that a secret reaches, so nothing like `ctgrind` is needed, and a secret cannot go to a C function. Drop calls of `explicit_bzero` and `memset_s` on locals: a function that holds a secret clears its registers and frame before it returns, and secrets in `Pia.Mem.Heap` memory are overwritten when it is given back. Keep the C code's Spectre barriers in mind: Pia has none yet, so do not port code that relies on them.
- **Templates become generics with concepts.** A concept's laws are proved for each type that meets it, so a `std::sort` comparator that is not a strict weak order is a compile error, not undefined behaviour.

<!-- example: be32.pia -->
```ocaml
(** C: p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3] *)
let be32 (p : [u8]) : u32
  requires len p >= 4
= let b0 : u32 = p.[0] in
  let b1 : u32 = p.[1] in
  let b2 : u32 = p.[2] in
  let b3 : u32 = p.[3] in
  ((b0 << 24) | (b1 << 16) | (b2 << 8) | b3)
```

## From Rust

- **`?` works the same way**, but error sets are closed variants and `a | b` is their union, so a caller's `handle` must cover exactly the errors that can reach it. There is no `From` conversion.
- **A panic path is a goal.** Indexing, `unwrap`, overflow in debug builds and `unreachable!()` become proof obligations; `abort ()` is Pia's `unreachable!()`, proved unreachable.
- **`as` casts truncate silently; Pia's narrowing is a goal.** Port `x as u8` as a `let y : u8 = x` and see whether it proves; if the truncation is meant, mask first (`x & 255`).
- **Borrows look familiar.** `&T` is the default parameter, `&mut T` is `borrowed inout mutable`, and a move is `moved`. Loans end at their last use, as with non-lexical lifetimes, and there are no lifetime annotations. As in Rust, a lender cannot be written while a loan is live, except through a `@keeps` parameter, which piac checks replaces none of its buffers: the place for an allocator that lends from itself, or a container's in-place update.
- **`unsafe` blocks have no counterpart in Pia code**; `unsafe` is only for calling a C function without a contract. A `// SAFETY:` comment in Rust becomes the `requires` that proves it.
- **Iterator chains become loops with invariants**, or calls taking lambdas; the verifier knows a lambda's body where it is passed.

<!-- example: rust_find.pia -->
```ocaml
(** Rust: xs.iter().position(|&x| x == key) *)
let found = type | Missing | At of usize

let position (xs : [u16]) (key : u16) : found
  ensures (match result with | At i -> i < len xs && xs.[i] = key | Missing -> true)
= let i : mutable usize = 0 in
  while i < len xs && xs.[i] <> key
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  if i < len xs then At i else Missing
```

## From OCaml

Pia's syntax is OCaml's, so the differences are easy to miss:

- **No shadowing.** `let x = x + 1 in` is an error; write `let x' = x + 1 in`. This includes builtins: a function cannot be called `add`, `len` or `old`.
- **Types are values**: `let t = type { ... }`, not `type t = { ... }`, and a generic type is a function, `let box = let (t : type) => type { slot : [t] }`.
- **Integers are bounded.** `int` exists only in specifications; code uses `u32`, `i64` or a range type.
- **No lists, no GC.** Use slices and arrays, or a `vec` from an allocator. Trees and lists are `let rec` variants whose links are boxes.
- **`for i = 0 to n - 1` is `for i in 0 .. n`**, half open. Indexing is `xs.[i]`, not `xs.(i)`.
- **No exceptions.** `raise` and `try ... with` become `result`, `?` and `handle`.
- **Functors become generics constrained by concepts**; a concept is a `let meta C (t : type) : concept = sig ... end` with laws.
- **A constructor has at most one payload.** `Node of tree * int * tree` becomes `Node of { left : box tree; key : u32; right : box tree }`.

## From Zig

Zig is the nearest in spirit: explicit allocators, `defer`, error sets, no shadowing and types as values.

- `comptime` code becomes `let meta` metaprograms; `comptime T: type` becomes `(t : type)`, deduced at calls. A `comptime` call of an ordinary function stays an ordinary call inside a metaprogram: Pia proves the function and runs it compiled (integers, `bool`, slices, arrays and records, and `arena` for memory, so `Pia.Mem`'s `vec` works), as C++'s `constexpr` functions run at compile time, once it has `costs` bounds for its loops.
- Error unions (`!T`) become `result t e`, `try` becomes `?`, and `catch` becomes a `handle` block. `errdefer` has no separate form: a `defer` already runs before an error leaves. A `close` whose error matters is `defer? close f`, and its error is reported beside the scope's own.
- `+%` becomes `@overflow(wrap)` on the function, `+|` is the same operator, and safety-checked illegal behaviour becomes a compile-time goal, so `ReleaseFast` loses nothing.
- Allocators are passed explicitly in both, and every Pia allocation returns a `result`.

## From Go and others

- **Go:** multiple returns with `err` become `result t e`; `defer` is the same word but runs at every exit of its sequence, not only the function's; goroutines over disjoint data become `spread`; a goroutine and an unbuffered channel used as a generator become a `Pia.Coro` coroutine, whose `yield` works at any call depth; slices are views as in Go, but cannot grow (a `vec` does).
- **Python, JavaScript:** a generator becomes a `Pia.Coro` coroutine; dynamic values become variants; port the type each value really has, and the bounds the code assumes become range types.
- **Ada/SPARK, Dafny, F\*:** contracts carry over almost directly (`requires`, `ensures`, `invariant`, `decreases`, ghost state as `spec`, and Dafny's `opaque` and `reveal` as `@opaque` on a spec function and `with f`); see [docs/comparison.md](../../docs/comparison.md).

## After the port

Porting older Pia (from an earlier piac) is a migration, not a port: run `piac migrate --from=<its piac version>` first ([docs/migrations.md](../../docs/migrations.md)), then act on what it suggests.

Run `piac --verify` (`piac-verify`) or send the functions to a REPL (`pia-mcp`, `pia-repl`). Each failed goal is one of: a porting artifact, defined behaviour that is meant (`@overflow(wrap)`), an assumption the original made silently (a `requires`), or a bug. Then take the lints' advice (`pia-idioms`) and move constant bounds into types.
