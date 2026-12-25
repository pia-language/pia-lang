// The cases of coro.pia on Rust's `async`, its stable coroutines, which
// have no stack: the compiler turns each into a state machine, polled by
// hand here with a waker that does nothing. A recursive walk boxes the
// future of each level, and a poll goes down through all of them. What
// times what is in coro.pia.

use std::cell::Cell;
use std::future::{poll_fn, Future};
use std::hint::black_box;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

extern "C" {
    fn micro_resume(x: i32) -> i32;
    fn micro_pause(x: i32) -> i32;
}

/// What crosses between a coroutine and its caller.
#[derive(Default)]
struct Slots {
    sent: Cell<u64>,
    out: Cell<u64>,
}

/// Hands v to the caller and waits for the next poll.
async fn give(s: &Slots, v: u64) -> u64 {
    s.out.set(v);
    let mut waited = false;
    poll_fn(|_| {
        if waited {
            Poll::Ready(())
        } else {
            waited = true;
            Poll::Pending
        }
    })
    .await;
    s.sent.get()
}

async fn count(s: &Slots, most: u64) -> u64 {
    let mut sent = s.sent.get();
    for i in 0..most {
        sent = give(s, i + sent).await;
    }
    0
}

async fn once(s: &Slots, own: u64) -> u64 {
    own + s.sent.get()
}

#[derive(Clone, Default)]
struct Node {
    key: u64,
    left: u32,
    right: u32,
}

fn walk<'a>(ns: &'a [Node], s: &'a Slots, i: u32) -> Pin<Box<dyn Future<Output = u64> + 'a>> {
    Box::pin(async move {
        let n = &ns[i as usize];
        if n.left != 0 {
            walk(ns, s, n.left).await;
        }
        give(s, n.key).await;
        if n.right != 0 {
            walk(ns, s, n.right).await;
        }
        0
    })
}

fn plant(ns: &mut [Node], at: u32, lo: u32, n: u32) {
    let l = n / 2;
    let r = n - l - 1;
    ns[at as usize] = Node {
        key: (lo + l) as u64,
        left: if l > 0 { at + 1 } else { 0 },
        right: if r > 0 { at + 1 + l } else { 0 },
    };
    if l > 0 {
        plant(ns, at + 1, lo, l);
    }
    if r > 0 {
        plant(ns, at + 1 + l, lo + l + 1, r);
    }
}

type Boxed<'a> = Pin<Box<dyn Future<Output = u64> + 'a>>;

#[no_mangle]
pub extern "C" fn mb_resume(n: i32, iters: i32) -> u64 {
    let s = Slots::default();
    let mut cx = Context::from_waker(Waker::noop());
    let mut f: Boxed = Box::pin(count(&s, iters as u64 * n as u64 + 1));
    let mut total = 0u64;
    unsafe { micro_resume(0) };
    for _ in 0..iters {
        for _ in 0..n {
            s.sent.set(1);
            if f.as_mut().poll(&mut cx).is_pending() {
                total += s.out.get();
            }
        }
    }
    unsafe { micro_pause(0) };
    total
}

#[no_mangle]
pub extern "C" fn mb_spawn(n: i32, iters: i32) -> u64 {
    let mut cx = Context::from_waker(Waker::noop());
    let mut total = 0u64;
    unsafe { micro_resume(0) };
    for _ in 0..iters {
        for i in 0..n {
            let s = Slots::default();
            // Kept, or the compiler runs it without making it.
            let mut f: Boxed = black_box(Box::pin(once(&s, i as u64)));
            s.sent.set(1);
            if let Poll::Ready(d) = f.as_mut().poll(&mut cx) {
                total += d;
            }
        }
    }
    unsafe { micro_pause(0) };
    total
}

#[no_mangle]
pub extern "C" fn mb_walk(n: i32, iters: i32) -> u64 {
    let mut ns = vec![Node::default(); 4096];
    plant(&mut ns, 1, 1, n as u32);
    let mut cx = Context::from_waker(Waker::noop());
    let mut total = 0u64;
    unsafe { micro_resume(0) };
    for _ in 0..iters {
        let s = Slots::default();
        let mut f = walk(&ns, &s, 1);
        while f.as_mut().poll(&mut cx).is_pending() {
            total += s.out.get();
        }
    }
    unsafe { micro_pause(0) };
    total
}
