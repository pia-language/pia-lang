//! The same server on Tokio's tasks, with no HTTP library (../README.md):
//! pingpong-tokio <workers> <port> <connections>.
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

const ANSWER: &[u8] =
    b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 4\r\n\r\npong";

/// How much of the empty line that ends a request was seen, after byte `c`.
fn next(seen: u8, c: u8) -> u8 {
    match (c, seen) {
        (b'\r', 2) => 3,
        (b'\r', _) => 1,
        (b'\n', 1 | 3) => seen + 1,
        _ => 0,
    }
}

async fn talk(mut s: TcpStream) {
    let mut buf = [0u8; 1024];
    let mut seen = 0;
    loop {
        let n = match s.read(&mut buf).await {
            Ok(n) if n > 0 => n,
            _ => return,
        };
        for &c in &buf[..n] {
            seen = next(seen, c);
            if seen == 4 {
                seen = 0;
                if s.write_all(ANSWER).await.is_err() {
                    return;
                }
            }
        }
    }
}

async fn serve(port: u16, many: usize) -> std::io::Result<()> {
    let l = TcpListener::bind(("127.0.0.1", port)).await?;
    let mut tasks = Vec::new();
    for _ in 0..many {
        let (s, _) = l.accept().await?;
        tasks.push(tokio::spawn(talk(s)));
    }
    for t in tasks {
        let _ = t.await;
    }
    Ok(())
}

fn main() -> std::io::Result<()> {
    let args: Vec<usize> = std::env::args()
        .skip(1)
        .map(|a| a.parse().expect("a number"))
        .collect();
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(args[0])
        .enable_io()
        .build()?;
    // On a worker, as the others accept.
    runtime
        .block_on(async move { tokio::spawn(serve(args[1] as u16, args[2])).await })
        .expect("the server's task")
}
