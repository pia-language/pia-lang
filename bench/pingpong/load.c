// Asks a ping-pong server for its answer over and over (README.md):
//   load <port> <threads> <connections> <requests> <rounds>
// Each thread keeps its share of the connections busy, each with one request
// under way at a time. A connection sends <requests> requests and ends; each
// is followed by another in its place, <rounds> in all. Prints the seconds,
// the requests a second and the 50th, 99th and 99.9th percentile of the times
// from request to answer, in microseconds.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

static const char kAsk[] = "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n";
static const char kEnd[] = "\r\n\r\npong";
enum { kTail = sizeof kEnd - 1, kBuckets = 1 << 20 };

struct conn {
  int fd;
  long asked, round;
  uint64_t at;
  size_t have;
  char buf[1024];
};

static int port, share;
static long requests, rounds;
static uint32_t *counts; // Answers by their time, in units of 100 ns.
static pthread_barrier_t ready;

static uint64_t now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static void die(const char *what) {
  perror(what);
  exit(1);
}

static void ask(struct conn *c) {
  c->have = 0;
  c->at = now();
  if (send(c->fd, kAsk, sizeof kAsk - 1, MSG_NOSIGNAL) != sizeof kAsk - 1)
    die("send");
}

static void begin(struct conn *c, int ep) {
  struct sockaddr_in to = {.sin_family = AF_INET,
                           .sin_port = htons((uint16_t)port),
                           .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  c->fd = socket(AF_INET, SOCK_STREAM, 0);
  if (c->fd < 0 || connect(c->fd, (struct sockaddr *)&to, sizeof to))
    die("connect");
  int on = 1;
  setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &on, sizeof on);
  c->asked = 0;
  struct epoll_event e = {.events = EPOLLIN, .data.ptr = c};
  if (epoll_ctl(ep, EPOLL_CTL_ADD, c->fd, &e))
    die("epoll_ctl");
}

static void *work(void *arg) {
  (void)arg;
  int ep = epoll_create1(0), left = share;
  struct conn *all = calloc((size_t)share, sizeof *all);
  for (int i = 0; i < share; ++i)
    begin(&all[i], ep);
  pthread_barrier_wait(&ready);
  for (int i = 0; i < share; ++i)
    ask(&all[i]);
  while (left) {
    struct epoll_event got[256];
    int n = epoll_wait(ep, got, 256, -1);
    for (int i = 0; i < n; ++i) {
      struct conn *c = got[i].data.ptr;
      ssize_t r = recv(c->fd, c->buf + c->have, sizeof c->buf - c->have,
                       MSG_DONTWAIT);
      if (r < 0 && errno == EAGAIN)
        continue;
      if (r <= 0) {
        fprintf(stderr, "the server ended a connection early\n");
        exit(1);
      }
      c->have += (size_t)r;
      if (c->have < kTail || memcmp(c->buf + c->have - kTail, kEnd, kTail))
        continue;
      uint64_t took = (now() - c->at) / 100;
      __atomic_fetch_add(&counts[took < kBuckets ? took : kBuckets - 1], 1,
                         __ATOMIC_RELAXED);
      if (++c->asked < requests) {
        ask(c);
        continue;
      }
      close(c->fd);
      if (++c->round == rounds) {
        --left;
        continue;
      }
      begin(c, ep);
      ask(c);
    }
  }
  free(all);
  close(ep);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc != 6)
    return 64;
  port = atoi(argv[1]);
  int threads = atoi(argv[2]);
  share = atoi(argv[3]) / threads;
  requests = atol(argv[4]);
  rounds = atol(argv[5]);
  counts = calloc(kBuckets, sizeof *counts);
  pthread_barrier_init(&ready, NULL, (unsigned)threads + 1);
  pthread_t *ids = calloc((size_t)threads, sizeof *ids);
  for (int i = 0; i < threads; ++i)
    pthread_create(&ids[i], NULL, work, NULL);
  pthread_barrier_wait(&ready);
  uint64_t start = now();
  for (int i = 0; i < threads; ++i)
    pthread_join(ids[i], NULL);
  double secs = (double)(now() - start) / 1e9;
  long total = (long)share * threads * requests * rounds;
  printf("%.3f %.0f", secs, (double)total / secs);
  const double at[] = {0.5, 0.99, 0.999};
  long sum = 0;
  for (int b = 0, k = 0; b < kBuckets && k < 3; ++b)
    for (sum += counts[b]; k < 3 && (double)sum >= at[k] * (double)total; ++k)
      printf(" %.1f", b / 10.0);
  puts("");
  return 0;
}
