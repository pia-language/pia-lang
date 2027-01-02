# 150. A mesh of nodes hosts only proved code, for a price that is known before it runs

Date: 2027-01-02

Status: Accepted (Dean, 2027-01-02), including that every cover is set aside in full by default and that nobody is billed until prices count real instructions. Sections marked "(Dean)" record answers that Dean gave on 2026-12-28. The prototypes named below work one by one. They are not joined, none has run on more than one real machine, and nothing is in the library. This ADR does not start the hosting service: each step below still needs its own go-ahead

Builds on [ADR 0062](0062-cost-bounds-in-contracts.md) (cost bounds), [ADR 0111](0111-signed-provenance-for-modules.md) (signed proofs), [ADR 0138](0138-coal-builds-proved-packages.md) and [ADR 0140](0140-whose-keys-coal-trusts.md) (packages and whose keys count), [ADR 0139](0139-embedded-repl-sessions.md) (embedded sessions) and [ADR 0149](0149-agree-on-each-key-separately.md) (how nodes agree).

## Context

Dean (2026-12-28) asked for a network of compute nodes that can keep growing, organises itself, shares work and storage, and hosts only code that is proved. Customers pay for what they use, within a budget. Nodes advertise what they can do and what they have free. A deployment is a package of Pia bytecode that each node compiles for itself, and it may improve its own code through its own REPL session. The [design doc](https://claude.ai/artifact/6bdqXpfrayopG7hBWG2DBt) has the diagrams, the worked runs and the sources.

Dean then named the problems to solve, from first principles:

| Problem today | Why it exists |
| --- | --- |
| Low prices need a commitment of a year or more | A machine costs the same when it is idle, so someone pays for that |
| The platform is chosen in advance | Nobody knows what a program costs on a machine until it has run there |
| Your own machines do not mix with other people's | Each owner has its own interface, network and accounts |
| Code and machines may be malicious | Whoever writes the code decides what it tries, and whoever holds the machine decides what happens |
| Staying up means paying for copies | Machines fail, and what was only in one of them is gone |
| Providers have no quick way to trade and settle | Work and payment never happen at the same moment |

One fact about proof shapes everything below. **Proof protects a node from the code it runs. It does not protect the code from the node**, because the owner of a machine can change what it does and read what it holds.

## Decision

### 1. A node runs a cell only if it is proved to stay in its port and its price

A *cell* is a piece of proved code. Its *port* is the contract that it must meet, and is all that it can reach. A deployment is a signed package of cells that says what it needs and names no machine.

- A node refuses a cell that is not proved, or that has a trusted item which its owner has not allowed.
- At first a node trusts the prover's signature (ADR 0111). Later it checks the proof itself.
- Code is named by its hash, and each node compiles it for its own chip. Two nodes never have to agree on machine code.
- A cell starts with no network port. Its owner has to grant one.

**A running deployment may rewrite itself by proof, inside what it was given. Only its owner, from outside, can give it more.** (Dean.) Its REPL session is one more cell, with a budget of its own. A new version is installed if it meets the same port at the same price, whoever wrote it. In `mesh.py` a version that gave the right answers with five steps where the port allows four was refused.

### 2. Every job has a proved price, and a meter is an explicit choice

(Dean.) A port states a bound on the work of each cell, by `costs`. The bound times the price in a node's offer is the most that the job can cost, and it is known before the job runs. A job with no useful bound, such as a search, says that it wants a meter. Then each step takes from its budget, and it stops cleanly when that is empty.

A budget is a *purse*: a `@linear @sealed` value that code can split and spend, and cannot copy, forge or lose. Each purse has a home of three voters (ADR 0149). The home gives each node a *grant*, charges it in full, and corrects that when a *receipt* says what was spent. Receipts may be late, repeated or lost, and the budget is still never passed.

`costs` counts loop steps and calls today, and these are not seconds. Until the JIT counts the instructions that it writes, a price is a bound on steps, and nobody is billed by it.

### 3. A node's offer is a promise with an end

An offer says what the machine is, what it has free, its price, and until when. A *booking* sets that room aside until a stated time. A node cannot book the same room twice. A deployment renews its bookings before they end, so nothing has to clean up after one that is gone.

A job compares offers just before it runs, and takes the cheapest one that it trusts, that has room and that its purse covers. So the platform is the result of a comparison and not a choice made in advance. Your own machines make the same kind of offer, at a price of 0 to you.

### 4. Nothing in the mesh knows all of it

No node does work that grows with the number of nodes faster than its logarithm.

- **Placing a job**: ask two nodes at random and take the better offer. There is no scheduler.
- **Missing a dead node**: each node checks one other at a time, as [SWIM](https://courses.grainger.illinois.edu/cs425/fa2022/dsn02-SWIM.pdf) does.
- **Names and budgets**: three voters in one *neighbourhood*, a small group of nodes near each other. A neighbourhood that gets too big splits, and one that gets too small joins another.
- **Stored blocks**: named by their hash, never changed, and found in a logarithmic number of steps, as in [Kademlia](https://cs.nyu.edu/~anirudh/CSCI-GA.2620-001/papers/kademlia.pdf).

### 5. Only what cannot be rebuilt is kept more than once

Inputs and stored data are kept with redundancy. Code is fetched again by its hash, and a job's state is rebuilt from its last snapshot and the inputs since then. That gives exactly the lost state, in at most one step for each of those inputs. A warm copy is an explicit choice, for a job that cannot pause.

This asks something of the code: the time, random numbers, replies from outside and the order of messages are inputs too, and are written down. Whatever a job sends out has a number, so that a repeat is ignored.

### 6. On a workstation, its user comes first

A mesh may include machines that people sit at, in offices around the world. Such a machine offers only the cores that its user leaves free, less a few spare. When the user wants more they get it at once, up to the whole machine, and jobs stop only if they are in the way. A stopped job is rebuilt elsewhere by section 5.

Workstations hold only what can be rebuilt. Budgets, names and the lasting copies of data live on machines that stay on.

### 7. The mesh opens in three rings

| Ring | May run | May hold secrets and vote |
| --- | --- | --- |
| Nodes that you run, on your own or rented machines | Anything | Yes. A job can ask for your own machines only, since a provider can read a rented one |
| Known operators, on a list of keys that can be revoked | What you allow | If you say so |
| Strangers | Jobs with no secrets, whose answers can be checked | Never |

**The mesh starts with the first ring: your own and rented machines together, all run by one owner.** (Dean.) It is useful before anyone else joins, and it needs no trust between strangers. Offers are signed from the start, so that the other rings need no new format.

**Two customers never share a micro-VM.** (Dean.) Proof keeps them out of each other's memory and does not hide timing ([ADR 0104](0104-hardware-attacks-are-theories.md)). So each customer has a micro-VM of its own on a node, with many cells inside.

### 8. Operators trade through a clearing house, in ordinary money

(Dean: trade resources as well as money, and quickly, or through a protocol that reconciles, with no cryptocurrency.) The clearing house keeps one ledger. Each member has a balance in everything that is traded, such as money or hours of a kind of machine, and each balance has a limit: credit for money, and what it has to offer for its own hours. A trade is an entry, and so is a swap of hours for hours. It happens in full or not at all, and no member can pass a limit.

Real money moves once a day, for the differences. Both sides keep each signed trade and compare one hash a day. If it differs, halving the list finds the trade that one side lacks. A newcomer starts with a credit of zero.

### 9. Insurers carry the risk of a failure, and futures the risk of a price

(Dean: participants like insurance providers, and futures contracts.)

- **Hours sold ahead** are one more thing in the ledger, for example GPU hours in March. An owner gets sure income, a buyer gets a sure price, and a buyer whose plans change can sell the hours on. So it is a commitment with a way out.
- **Cover** is sold by a member for a premium. It pays when the ledger itself shows that a booking was not delivered or a bill was not paid. It pays the loss, once, and never a profit. **The full amount of every cover is set aside, so a claim can always be paid.** An insurer that holds less must say so in its offer, and its buyers see it.
- **Futures** are settled each day against a margin from each side. What some gain the others lose, and nobody ends a day short while the price stays inside the day's limit.

A member with no cover and no credit buys only with what it has paid in.

## What is shown so far

The goal counts are from `piac --verify`. The simulations use made-up loads.

| Claim | Evidence |
| --- | --- |
| A purse cannot be forged, copied, lost or overspent | `budget.pia`; `piac` refuses each attempt |
| A budget holds when receipts are late, repeated or lost | `settle.pia`, 112 goals |
| A node never books the same room twice | `node.pia`, 73 goals |
| A job takes the cheapest offer that will do | `choose.pia`, 20 goals |
| A rebuilt job is exactly the lost one | `recover.pia`, 45 goals; a session killed at five points of a job gave the same answer each time |
| A workstation always gives its user the cores they ask for | `lend.pia`, 106 goals |
| Trades balance, and no limit is passed | `clear.pia`, 114 goals |
| Every cover can be paid; nobody ends a day of futures short | `cover.pia`, 73 goals; `futures.pia`, 87 goals |
| Two questions place a job, at any size | Simulated: 2.0 nodes asked on average at 100 nodes and at 100,000, 80% full. No failures or stale answers |
| Work follows the free machines | Simulated: a week, 1,200 workstations in six offices, one office joining and one leaving. No job was lost, and 63% of the free cores were used. No network or sleeping machines |
| Nodes replace a dead voter and finish a dead node's job | QEMU, from the work behind ADR 0149 |

Each proof is about one piece and its own state. The code that carries messages between the pieces is not proved.

## What this does not solve

- **What code is for.** A stolen purse can pay for mining, and a cell with a network port can send spam. The loss is limited to the purse, and the owner signs every package.
- **A gap after a failure.** A node has to be missed before its job moves, which took two to three seconds in QEMU.
- **A lying machine.** It can take its grant for work that it did not do, and can read its data. Checking answers limits the first. Nothing here prevents the second.
- **The law.** Holding other people's money, selling insurance and running a market are regulated. Licensed firms would do these as members, and the mesh gives them the ledger and the proofs. This needs legal advice before section 8 or 9 is offered to anyone.

## Alternatives

- **A central scheduler**, as in Kubernetes. It is simpler and places jobs better in one cluster. It is also a part that must know every node, and one owner has to run it for all.
- **A blockchain for offers and payment**, as [Akash](https://akash.network/docs/learn/core-concepts/providers-leases/) has. It lets people who know nothing of each other agree on who paid. Here operators are known by their keys, so a ledger that they chose is enough. Dean ruled cryptocurrencies out.
- **Isolation and limits without proof**, as most clouds do. Any code can run, and a runaway job is stopped while it runs. There is then no price before the run, and no safe way for code to change itself.
- **Copies of every job.** This has the shortest gap, and pays for each job two or three times. Copies of the same code also share its bugs.
- **Secure hardware instead of rings.** In 2025 [TEE.fail](https://tee.fail/) took signing keys out of such processors with cheap equipment and access to the machine, which the owner of a node always has.

## Steps

Sizes are relative. Each step ends in something that runs.

1. **One deployment on five QEMU nodes** that play your own and two providers' machines, each with a price. The job takes the cheapest offer it trusts, that node dies, the job is rebuilt on another, and no money is lost. This joins the prototypes and shows whether they fit. Size M.
2. **The gate checks signatures** on packages and offers. Size S.
3. **The JIT** learns loops and memory, and counts the instructions that it writes. Size L.
4. **A deployment's own session** on the mesh. It needs an operating system, so it runs beside the small images at first. Size M.
5. **Neighbourhoods** that split and join, and lasting names and data. This waits for steps 3 and 4 of ADR 0149. Size L.
6. **Real machines**, yours and rented, with encrypted connections. This waits for the embedding and networking milestone. An organisation's workstations come here too. Size L.
7. **The hosting service**: accounts, a price list and bills. Size M.
8. **Known operators**, with the clearing house and hours sold ahead. Size L.
9. **Cover, then futures**, which need many traders to work. Size M.
10. **Strangers**, for jobs whose answers can be checked. Size L.

## How the ADR checklist holds

- **Strongest guarantee by default.** A proved price, a micro-VM for each customer, a cover that is fully set aside, and no network port are the defaults. A meter, a warm copy, a smaller reserve and a wider port are each asked for by name. What is trusted is the prover or its signature, the JIT until it is proved, the clocks' bound of ADR 0149, and each operator for its own machines.
- **No version numbers.** This is for a later release. Steps 1 to 5 do not wait for a milestone, and step 6 waits for embedding and networking.
- **Deferred steps.** Until step 2 there is a demo and nothing to use, since a gate that checks no signature is not a gate. Until step 3 a price bounds steps and no bill is made from it. Until step 5 a mesh is one neighbourhood and says so. Until step 8 there is one owner and no market. So no piece ships under a name that promises more than it does.
- **No workarounds in public APIs.** No library interface is fixed here. A purse, a booking and a receipt are types of their own, and not numbers passed beside a job.
- **Benchmarks.** None is promised here. When placement or recovery is compared with another system, both keep the same data safe and survive the same failures, and build times are reported.

## Consequences

- Only Pia code can be hosted. Code in C or Rust has no proof, so it is no cell, and a deployment cannot bring a library that calls it unless its owner trusts that library by name.
- Writing a deployment takes more work than on other clouds, since each cell needs a bound on its cost and its hidden inputs written down.
- The unit of a price becomes part of the public contract once there is a bill, so it has to be right in step 3.
- The mesh is a large system beside the compiler. Most of it would be a program that uses the library, and would find gaps in Pia as the demos have.

## Open questions

These are answered when the work starts:

- what an hour of a machine is, so that hours of two owners can replace each other, and the units for memory, disk and network;
- how large a neighbourhood is, and when it splits;
- how a job reads much data that is far away, and how offers price moving it;
- which parts belong in `lib/Pia`, and which in a repository of their own.
