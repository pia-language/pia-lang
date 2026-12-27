# The default heaps under load

Pia's boxes against glibc's malloc and TCMalloc ([#2026](https://github.com/pia-language/pia-lang/issues/2026), [ADR 0132](../../docs/adr/0132-types-share-spans-through-one-span-pool.md)). `heaps.pia` boxes with `Pia.Mem.Box`, and `heaps.cpp` does the same work with `new` and `delete`, linked once with glibc's malloc and once with TCMalloc. Both sides start empty, write every object, read it back and free all they make. `driver.cc` runs one case a process and prints nanoseconds for each object and MiB resident.

| Case | What it asks |
| --- | --- |
| `pair` | what the shortest life of an object costs, on one thread and on several at once |
| `types` | the same over 64 types, each with a heap of its own |
| `batch` | many objects at once: page faults and TLB misses weigh in |
| `handoff` | objects that another thread frees |
| `beside` | false sharing: a thread reads objects of 32 bytes while another frees those between them, on the same cache lines or on others |
| `shift` | whether the memory of one type goes to the next: 2M objects, all but 2% dropped, then 2M of another type |

```sh
bazel build -c opt //bench/heaps:heaps_pia //bench/heaps:heaps_malloc //bench/heaps:heaps_tcmalloc
python3 bench/heaps/run.py
```

`run.py` runs the three programs in turn and prints the medians as a table. It gates nothing: times depend on the machine. The numbers of one are in the ADR, and what each program takes to build is in [build times](../../docs/build-times.md).
