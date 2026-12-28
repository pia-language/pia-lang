# A ping-pong server, against Go and Tokio

A server that answers every HTTP request with `pong` ([#989](https://github.com/pia-language/pia-lang/issues/989), [ADR 0119](../../docs/adr/0119-coroutines-on-stacks-proved-big-enough.md)). The work for each request is as little as it can be, so what is measured is the runtime: waiting for a socket, waking the task whose socket is ready, and starting and ending a task for each connection.

| Server | What it is |
| --- | --- |
| `pingpong.pia` | `Pia.Task.Crew` and its sockets: a task with a stack of its own for each connection |
| `tokio/` | Tokio's tasks and sockets: a stackless future for each connection |
| `gonet/` | Go's goroutines and its `net` package |
| `gohttp/` | the same with Go's `net/http`, which reads headers, checks them and sets a date, so it does more than the others |

The first three do the same work: they look for the empty line that ends a request, a byte at a time, and write the same 68 bytes. All four start with nothing allocated, have as many workers as they are told, serve a given number of connections, wait for every task to end, free what they took and exit. Nothing is set up for a benchmark: no buffer is shared between connections, and no server is told how many will come at once.

`load.c` is the other side, one thread for each processor it has, with `epoll`. `run.py` runs each case against each server in turn, gives the servers one half of the processors and the load the other, and prints the medians.

| Case | What it asks |
| --- | --- |
| 64 connections kept open | the cost of a request, with few tasks |
| 1,000 connections kept open | the same with many more tasks than processors |
| a connection for each request | the cost of accepting, starting a task, ending it and closing |

```sh
bazel build -c opt //bench/pingpong:pingpong //bench/pingpong:load
(cd bench/pingpong/tokio && cargo build --release --locked)
(cd bench/pingpong/gonet && go build -o /tmp/pp/gonet main.go)
(cd bench/pingpong/gohttp && go build -o /tmp/pp/gohttp main.go)
cp bazel-bin/bench/pingpong/pingpong /tmp/pp/pia
cp bazel-bin/bench/pingpong/load /tmp/pp/load
cp bench/pingpong/tokio/target/release/pingpong-tokio /tmp/pp/tokio
python3 bench/pingpong/run.py --bin /tmp/pp
```

It gates nothing: the numbers depend on the machine, and most of a request's time is the kernel's. Those of one machine are in [Performance](../../docs/performance.md), and what each server takes to build is in [build times](../../docs/build-times.md).
