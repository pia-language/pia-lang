#include "comptime/SpreadRuntime.h"

#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <mutex>
#include <utility>

#include "mlir/ExecutionEngine/AsyncRuntime.h"

namespace pia::comptime {

namespace {

namespace rt = mlir::runtime;

// The tasks of one outermost spread, and of the spreads inside it, that a
// worker has not left yet. A task marks itself done in its group and then
// frees its frame, which is still the spread's code.
class Running {
public:
  void enter() {
    std::lock_guard<std::mutex> lock(mutex_);
    ++count_;
  }
  void leave() {
    std::lock_guard<std::mutex> lock(mutex_);
    if (--count_ == 0)
      none_.notify_all();
  }
  void wait() {
    std::unique_lock<std::mutex> lock(mutex_);
    none_.wait(lock, [&] { return count_ == 0; });
  }

private:
  std::mutex mutex_;
  std::condition_variable none_;
  size_t count_ = 0;
};

// Where this thread is: the outermost spread it runs a part of, whether as
// one of its workers, and otherwise how many spreads it has open.
struct Place {
  std::shared_ptr<Running> running;
  bool worker = false;
  unsigned open = 0;
};
thread_local Place place;

struct Task {
  rt::CoroHandle handle;
  rt::CoroResume resume;
  std::shared_ptr<Running> running;
};

void runTask(void *p) {
  std::unique_ptr<Task> task(static_cast<Task *>(p));
  Place before = std::exchange(place, Place{task->running, true, 0});
  task->resume(task->handle);
  place = std::move(before);
  task->running->leave();
}

// A task that runTask runs, counted from now on.
void *counted(rt::CoroHandle handle, rt::CoroResume resume) {
  if (!place.running)
    place.running = std::make_shared<Running>();
  place.running->enter();
  return new Task{handle, resume, place.running};
}

rt::AsyncGroup *createGroup(int64_t size) {
  if (!place.worker && place.open++ == 0)
    place.running = std::make_shared<Running>();
  return rt::mlirAsyncRuntimeCreateGroup(size);
}

void awaitAllInGroup(rt::AsyncGroup *group) {
  rt::mlirAsyncRuntimeAwaitAllInGroup(group);
  if (place.worker || --place.open > 0)
    return;
  std::exchange(place.running, nullptr)->wait();
}

void execute(rt::CoroHandle handle, rt::CoroResume resume) {
  rt::mlirAsyncRuntimeExecute(counted(handle, resume), runTask);
}

void awaitTokenAndExecute(rt::AsyncToken *token, rt::CoroHandle handle,
                          rt::CoroResume resume) {
  rt::mlirAsyncRuntimeAwaitTokenAndExecute(token, counted(handle, resume),
                                           runTask);
}

void awaitValueAndExecute(rt::AsyncValue *value, rt::CoroHandle handle,
                          rt::CoroResume resume) {
  rt::mlirAsyncRuntimeAwaitValueAndExecute(value, counted(handle, resume),
                                           runTask);
}

void awaitAllInGroupAndExecute(rt::AsyncGroup *group, rt::CoroHandle handle,
                               rt::CoroResume resume) {
  rt::mlirAsyncRuntimeAwaitAllInGroupAndExecute(group, counted(handle, resume),
                                                runTask);
}

} // namespace

llvm::orc::SymbolMap spreadRuntime(llvm::orc::MangleAndInterner interner) {
  llvm::orc::SymbolMap map;
  auto add = [&](const char *name, auto *function) {
    map[interner(name)] = {llvm::orc::ExecutorAddr::fromPtr(function),
                           llvm::JITSymbolFlags::Exported |
                               llvm::JITSymbolFlags::Callable};
  };
  add("mlirAsyncRuntimeCreateGroup", createGroup);
  add("mlirAsyncRuntimeAwaitAllInGroup", awaitAllInGroup);
  add("mlirAsyncRuntimeExecute", execute);
  add("mlirAsyncRuntimeAwaitTokenAndExecute", awaitTokenAndExecute);
  add("mlirAsyncRuntimeAwaitValueAndExecute", awaitValueAndExecute);
  add("mlirAsyncRuntimeAwaitAllInGroupAndExecute", awaitAllInGroupAndExecute);
#define PIA_AS_IT_IS(name) add(#name, rt::name)
  PIA_AS_IT_IS(mlirAsyncRuntimeAddRef);
  PIA_AS_IT_IS(mlirAsyncRuntimeDropRef);
  PIA_AS_IT_IS(mlirAsyncRuntimeCreateToken);
  PIA_AS_IT_IS(mlirAsyncRuntimeCreateValue);
  PIA_AS_IT_IS(mlirAsyncRuntimeAddTokenToGroup);
  PIA_AS_IT_IS(mlirAsyncRuntimeEmplaceToken);
  PIA_AS_IT_IS(mlirAsyncRuntimeEmplaceValue);
  PIA_AS_IT_IS(mlirAsyncRuntimeSetTokenError);
  PIA_AS_IT_IS(mlirAsyncRuntimeSetValueError);
  PIA_AS_IT_IS(mlirAsyncRuntimeIsTokenError);
  PIA_AS_IT_IS(mlirAsyncRuntimeIsValueError);
  PIA_AS_IT_IS(mlirAsyncRuntimeIsGroupError);
  PIA_AS_IT_IS(mlirAsyncRuntimeAwaitToken);
  PIA_AS_IT_IS(mlirAsyncRuntimeAwaitValue);
  PIA_AS_IT_IS(mlirAsyncRuntimeGetValueStorage);
  PIA_AS_IT_IS(mlirAsyncRuntimGetNumWorkerThreads);
#undef PIA_AS_IT_IS
  return map;
}

} // namespace pia::comptime
