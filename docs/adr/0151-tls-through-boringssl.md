# 151. TLS comes from BoringSSL, which works on bytes in memory and never on a socket

Date: 2027-01-02

Status: Proposed. The design is drawn on the [design page](https://claude.ai/artifact/5biiDefgMNuRgVypNstKew), and `Pia.Tls` is built as written here. Carries out the TLS part of [ADR 0081](0081-release-0-2-0-gates.md), which left the list of calls and their contracts to this ADR. Builds on [ADR 0119](0119-coroutines-on-stacks-proved-big-enough.md) (green threads) and [ADR 0057](0057-posix-module-per-target-behind-one-interface.md) (rows with contracts over C).

## Context

The HTTP/2 server needs TLS with ALPN, which is how a client and a server settle on h2. Dean decided that Pia's libraries take TLS from BoringSSL, only where they need it. Three things had to be found out:

- **Whether it can wait as tasks do.** BoringSSL can read and write a socket itself. Then a task would block its worker, or BoringSSL would have to be told about Pia's poller.
- **Whether it builds under Bazel** for Linux on x86_64 and macOS on arm64. The Bazel registry has it as a module, pinned by hash, whose own checks build both.
- **What is to be believed.** C's pointers, lengths and return codes are where such a binding goes wrong.

## Decision

### 1. BoringSSL sees two buffers in memory

Each session has a BIO pair of 17,408 bytes each way. The longest record of TLS 1.3 is 16,645 bytes, so one always fits. Pia moves the bytes between the pair and the socket. So BoringSSL never waits, and a call of it says that it needs more input or more room.

### 2. Three modules, one of them trusted

| Module | Has | Trust |
| --- | --- | --- |
| `Pia.Tls.Boring` | one row for each C function, with a contract | each row is trusted, and in `--trust-report` |
| `Pia.Tls.Session` | one side of a connection, in memory: `greet`, `open_some`, `seal_some`, `feed`, `drain` | proved |
| `Pia.Tls` | sockets, tasks and time limits | proved |

C's objects are numbers in `Boring`. Its contracts speak of them with predicates that only its own calls can give, such as `is_session ssl`. `Session` wraps each in a `@linear @sealed` type, so that it has one owner and is freed once. A program that does not use green threads can use `Session` alone.

### 3. The calls and their contracts

| Calls | Asks | Promises |
| --- | --- | --- |
| `TLS_method`, `SSL_CTX_new`, `SSL_new`, `BIO_new_bio_pair`, `BIO_new_mem_buf`, `PEM_read_bio_X509`, `PEM_read_bio_PrivateKey`, `SSL_CTX_get_cert_store` | a live object to make it from, and a length within the text | 0, or a live object of its kind |
| `SSL_CTX_free`, `SSL_free`, `BIO_free`, `X509_free`, `EVP_PKEY_free` | a live object | nothing |
| `SSL_CTX_set_min_proto_version`, `SSL_CTX_set_alpn_protos`, `SSL_CTX_set_alpn_select_cb`, `SSL_select_next_proto`, `SSL_CTX_set_verify`, `X509_STORE_add_cert`, `SSL_CTX_use_certificate`, `SSL_CTX_add1_chain_cert`, `SSL_CTX_use_PrivateKey`, `SSL_set_mode`, `SSL_set_bio`, `SSL_set_accept_state`, `SSL_set_connect_state` | live objects, and a length within the list | nothing: the code is looked at |
| `SSL_set1_host`, `SSL_set_tlsext_host_name` | a live session, and a name that ends in a zero byte | nothing: the code is looked at |
| `SSL_do_handshake`, `SSL_shutdown` | a live session | at most 1 |
| `SSL_read`, `SSL_write`, `BIO_read`, `BIO_write` | a live object, and a count within the buffer | at most the count |
| `SSL_get_error`, `SSL_get0_alpn_selected`, `ERR_get_error`, `ERR_clear_error` | a live session, where there is one | a name of at most 255 bytes |

The types of each row are not trusted. `tests/std/extern_rows.py` turns the rows into C++ that compiles only if each has the widths, the signs and the `const` of BoringSSL's headers, and `tests/std/tls_rows.cc` does the same for each constant.

### 4. A lock for the session, and a turn for each direction

BoringSSL allows one thread at a time in a session, and keeps its list of errors per OS thread. So `Pia.Tls` holds a `Pia.Task.Crew.Lock` over a call and the questions about its result, and never over a wait.

The bytes on the socket must be in the order in which the session made them. So whoever sends has the turn to send until its last byte is on the socket, and whoever receives has the turn to receive. One task of each kind goes on beside the other.

If a write to the socket fails, some of a record may be lost, and the session seals nothing more. It still opens what comes.

### 5. The strict choice is the only one

- **TLS 1.3**, and nothing older.
- **A client checks the certificate and the host's name.** No option turns that off.
- **A server that speaks only h2 refuses a client that does not settle on it**, one that offers nothing included.
- **A connection that ends without TLS's own goodbye is an error**, never an end of file, since anybody between the two sides can cut it.

### 6. Names with a prefix, and Apache 2.0 throughout

The Bazel module puts `bssl_bzl_` before every C name, so a program may link an OpenSSL too. Every source file of `libssl` and `libcrypto`, and every script that writes their assembly, is under Apache 2.0, or is a table or generated code under the licence of the folder it is in, also Apache 2.0. None is under a GPL. The Go code that BoringSSL's licence file names is in its test runner, which nothing of Pia's builds.

### 7. BoringSSL comes with the toolchain

`lib/libpia_tls.a` is `libssl` and `libcrypto` as one archive, 12 MB, built from the same pin (`src/runtime/tls`). coal links it into a program whose modules import `Pia.Tls.Boring`, by themselves or through others, and names it in each build as code that no proof covers. Whoever links it needs no C++ library on Linux: it is built without exceptions, and the three functions of that library that it still calls are in the archive. Its licence is beside it.

A program that links it statically keeps the BoringSSL it was built with, so a security fix reaches it when it is built again with a newer toolchain.

## What is deferred

| Step | What ships without it |
| --- | --- |
| Client certificates | servers cannot ask who a client is |
| The system's trust store | a client names the authorities it trusts |
| Less memory for idle connections | at least 52 KB for each that waits in `receive` |

## Consequences

- A worker is never kept waiting by TLS, whatever the other side does.
- Sealing and opening of one connection do not run at once, since the session has one lock. Different connections do not share one.
- That BoringSSL speaks TLS correctly is believed. The tests check it on examples, in memory and over sockets.
- Security fixes to BoringSSL reach Pia when the pin in `MODULE.bazel` moves, which is for us to do.

The checklist: the defaults are the strongest (section 5); no version is named; the deferred steps are above, and none weakens what `Pia.Tls` is called; no parameter stands in for a missing concept; no benchmark is promised.
