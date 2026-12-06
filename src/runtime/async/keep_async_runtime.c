// Makes the linker take MLIR's async runtime into libmlir_async_runtime
// (BUILD.bazel): one reference pulls in its object, which holds every
// `mlirAsyncRuntime*` function a spread calls.
extern void mlirAsyncRuntimeExecute(void);
void (*const pia_keep_async_runtime)(void) = mlirAsyncRuntimeExecute;
