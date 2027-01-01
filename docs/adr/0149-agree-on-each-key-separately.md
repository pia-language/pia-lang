# 149. Nodes agree on each key separately, and where an order is needed it is a log of such keys

Date: 2026-12-30

Status: Accepted (Dean, 2027-01-01), section 4 included. Section 1 records Dean's answer on the decision dashboard (2026-12-30): Paxos for each key, instead of one Raft log for everything. Three prototypes run in QEMU; nothing is in the library yet

Builds on [ADR 0102](0102-theories-and-models-are-checked-not-trusted.md) (code that refines a theory), [ADR 0129](0129-a-catalogue-of-reusable-theories.md) (the catalogue of theories), [ADR 0142](0142-profiles-say-what-a-build-has.md) (what a target offers) and [ADR 0146](0146-a-storage-engine-that-runs-pushed-code.md) (the storage engine).

## Context

Dean (2026-12-28) asked for a mesh of nodes in the manner of Erlang, with a shared store that copies its keys to several nodes, for a mesh that heals itself when a node dies, and for a replicated database with SQL. The [design doc](https://claude.ai/artifact/MFbkraCZJdGf4EHqUx3uAi) has the diagrams and the demos.

All three need nodes to agree while messages are lost and nodes stop. There are two usual ways:

- **One log for everything.** [Raft](https://raft.github.io/raft.pdf) elects a leader, entries flow only from the leader to the others, and every write takes its place in one order.
- **One decision for each key.** Each key runs [Paxos](https://lamport.azurewebsites.net/pubs/paxos-simple.pdf) on its own. Any node may write, and nothing orders one key against another. [CASPaxos](https://arxiv.org/abs/1802.07000) also replicates state without a log of commands.

The prototypes use the second:

| Prototype | What it shows | Goals proved |
| --- | --- | --- |
| Store | Write-once keys on three voters, with 30% of messages lost, 30% repeated and all delayed | 311 |
| Mesh that heals | The voters replace a dead voter by themselves, 3.1 s after it is killed in the demo | 467 |
| SQL database | Three copies of a table, equal to SQLite's after each of two stress runs of 240 writes | 1,025 |

## Decision

### 1. A key is written once, and each key is a decision of its own

(Dean, dashboard.) A key has no value, or one value that never changes. A write asks the voters for promises, then for votes, and a value is decided when a majority has voted for it in one ballot. A second writer of the key is told the value that it already has.

There is no leader and no log under the keys. Two keys share no state, so a slow key does not hold up another.

A node that knows a key's value answers a read by itself, with no messages, and the answer cannot be out of date. A node that does not know it says `Unknown`, which is a different answer from "nobody has written it". The caller may then ask the voters.

### 2. The proof is a theory, and a message is a fact that stays true

The theorem is that two decisions about a key have the same value:

```text
one_value:  decided k n v  and  decided k n' v'  imply  v = v'      for any ballots n and n'
```

The theory describes each voter by every vote it ever cast. Three steps change that state: a promise, a proposal and a vote. Each step keeps one invariant, and the theorem follows from it.

Each message states a fact about its sender that no later step can make false, such as "I have promised ballot 7, and had last voted in ballot 3 for this value". So a message may come late, twice, in any order or never. The proof needs no model of the network, and the transport does not have to be reliable.

The theory goes in `lib/Pia/Theory`, with code that refines it. It is more general than the prototypes, which name their nodes one by one:

- **Any voters.** The prototypes have three. The theory takes any set of quorums in which every two share a voter, with models for three and five voters.
- **Any values** of a type that can be compared. The prototypes hold 64 bits.
- **Any number of changes of voters.** The prototype's theorem covers one change. That a second change is also safe is argued there, from the wait between the two.

### 3. The list of voters is a key too

Each list of voters has a number, and list 8 is a write-once key that the voters of list 7 decide. A ballot begins with the number of its list, so a later list always has higher ballots. While a list is new, a writer needs a majority of the old voters and a majority of the new ones. Raft's joint consensus asks for both majorities in the same way.

- One voter changes at a time, and the next change waits until the old list is done.
- The old list is done when every key it decided has expired or has been written again under the new list.
- Nodes tell each other that they are alive. When a voter is silent too long, any node may propose the next list. If two nodes propose at once, the key has one value, as every key does.

A wrong guess that a voter is dead costs a change of voters, and never an answer.

### 4. A key is kept unless its writer gives it a time limit

A key with no time limit is kept, and is copied to each new voter before an old list is done. A key with a time limit is a cache entry, and is forgotten when its time is up. The limit is in the key's type, so code that needs a value to last cannot be given one that may go.

Dean's cache (2026-12-28) has immutable keys that go only by their time limit, and that is the second kind. The first kind is new here. The entries of a log need it, and so do the versions of deployed code.

Nothing is deleted by message, since a late message could bring the key back. A voter forgets a key, and its votes, only when no message about it can still count. This rests on clocks that agree within a stated bound. The bound is an axiom of the theory's clock, and the trust report lists it. The prototypes argue that forgetting is safe; the library has to prove it from that axiom.

### 5. Where an order is needed, it is a log of keys

A database needs an order between its writes. Its log is made of write-once keys: entry 1, entry 2 and so on. A writer proposes for the first entry that it does not know. If another writer wins that entry, it tries the next one. There is no second protocol to prove, and only the data that needs an order pays for one.

- **Each entry holds a ticket** that the client chose, and the statement is stored under the ticket. A client that got no answer asks any node again with the same ticket, and the statement counts only the first time its ticket comes up.
- **The same log gives the same state.** Two nodes that start alike and run the same entries hold the same tables, whatever their speed. This is a theorem in the prototype, for any log it can hold.
- **A snapshot lets old entries go.** A snapshot is the state after entry `n`, and its hash is a write-once key. Entries up to `n` may be dropped once a majority holds that snapshot, and a voter then refuses any message about them. The prototype has none, and has room for about 250 writes.

The log carries statements to the storage engine of ADR 0146, which still has one writer at a time: the log says which statement is next.

### 6. What a voter promises must survive it

A voter that forgets a promise can break the theorem. So where the votes are stored is in the type of the mesh, as `db memory` and `db file` are in ADR 0146:

- **In memory**: a node that restarts is a new node with a new name, and joins through section 3. Data survives while a majority of voters runs.
- **In a file**: a promise or a vote is on the device before its message is sent, by the crash rule of ADR 0146, and the node returns under its own name.

Only a mesh whose votes are in files promises that a kept key survives all nodes stopping.

### 7. Voters trust each other

A voter that lies can break agreement, so voters are nodes that one owner runs or has chosen by name. A node that nobody vouches for may do work, and never votes. Agreement among nodes that lie needs a different protocol with more voters, and is not planned here. Messages between nodes are authenticated, so that no one else can speak as a voter.

## What this costs

| | A key on its own | A Raft log |
| --- | --- | --- |
| Who may write | Any node | The leader; others pass the write on |
| Round trips for a write | Two: promises, then votes | One from the leader, once it is elected |
| When a node dies | Writers go on with the other voters | If it was the leader, writes wait for an election |
| Order between keys | None, unless they are in a log | Always |
| Many writers at once | Apart on different keys; on one log they compete for the next entry | The leader puts them in order |

So a busy log is where Raft does better. If measurements show that this matters, one writer can ask for promises over a run of entries at once, and then needs one round trip for each. Lamport describes this for Paxos. The theorem stays the same, because a promise for many entries is a promise for each. Another node can still outbid that writer at any time, so it is a faster path and not a new role.

Agreement is proved, and progress is not. Two writers may keep outbidding each other for a while. They wait for different times before they try again, which makes that unlikely, and no protocol of this kind can rule it out if messages may take any time. With fewer than a majority of voters alive, the mesh serves what it knows and accepts nothing new.

## Alternatives

- **Raft under everything.** One order for all keys, which a cache, a job or the name of a service does not need, and a leader whose loss stops every write until there is another. It would also need its own proof of elections and of the log.
- **Raft for the database and Paxos for the keys.** The best speed for each, and two protocols to prove, change and keep right. Section 5 gives the database its order from the proof that is already there.
- **Values that merge** (such as counters and sets that nodes update apart). They need no agreement at all, and can never refuse a second writer. They can be added beside this for data that allows it.

## Steps

Sizes are relative.

1. **The theory** of section 2, for any quorums, values and number of changes, with its models. Size M ([#2490](https://github.com/pia-language/pia-lang/issues/2490)).
2. **A node's part, over any transport**: promise, vote, propose and learn, proved to refine the theory. This includes the loop that receives and sends messages, which the prototypes do not prove. Keys have a time limit, and forgetting is proved from the clock's bound. Size L ([#2491](https://github.com/pia-language/pia-lang/issues/2491)).
3. **Lists of voters** and healing. Size M ([#2492](https://github.com/pia-language/pia-lang/issues/2492)).
4. **Kept keys**: copied to new voters, with votes in memory or in a file. The file waits for the device theory of ADR 0146 ([#2383](https://github.com/pia-language/pia-lang/issues/2383)). Size L ([#2493](https://github.com/pia-language/pia-lang/issues/2493)).
5. **The log**: tickets, the theorem that the same log gives the same state, and snapshots. Size L ([#2494](https://github.com/pia-language/pia-lang/issues/2494)).

Steps 1 and 2 need no networking library. They can be tested with threads and a transport that loses messages on purpose.

## How the ADR checklist holds

- **Strongest guarantee by default.** A key is kept unless its type gives a time limit. `Unknown` is never reported as "not written". The clocks' bound, the honesty of voters and the device's promise are what is trusted, and the trust report lists them.
- **No version numbers.** This is for a later release, on the way to the embedding and networking milestone's and the data milestone's demos. Neither demo needs it.
- **Deferred steps.** Until step 4, every key must have a time limit, and the type says so: there is no kept key that is silently lost. Until step 5's snapshots there is no log in the library, because a log that fills up is not one. A log ships with its snapshots or not at all. Merging values, lying voters and a run of promises are left out, and nothing in the names suggests them.
- **No workarounds in public APIs.** A mesh takes its transport, clock and storage once, when it is made. A write returns the decided value, so nobody has to read after writing to learn who won.
- **Benchmarks.** The log is compared with a Raft implementation on the same machines, with the same number of voters, the same message loss, and durable votes on both sides or on neither, and with build times.

## Consequences

- One proof serves the cache, names, jobs, lists of voters, versions of deployed code and the database's log.
- A program must say which of its data needs an order, by putting it in a log. Two keys written one after the other may be seen in the other order by another node.
- Every write asks for two round trips at first, and a busy log will show it.
- A value that changes is a series of keys, one for each version, and finding the newest one is a read of the log.
- A small mesh still needs three voters to survive the loss of one.

## Open questions

These are answered when the work starts:

- how large a value may be before it is stored under its hash instead, which would add the hash to what is trusted;
- whether each key hashes to voters of its own, or one list of voters serves the whole mesh as in the prototypes;
- the names of the modules and types.
