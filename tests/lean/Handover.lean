/-
Handing data from one thread to the next (#81): why `Pia.Sync.Handover` is
sound, for any number of threads.

What the model takes from Pia's checks:

* A `gap`, a `number`, a `pen` and a `glass` are `@linear` and `@sealed`: only
  the steps below make or use one, and nobody has two of one. So each number is
  in one place (`World.place`), and a slot has one gap or none (`Slot.holder`).
* A number is used only at the desk or board that gave it out: the functions
  require that its `id` is the desk's, which nothing says of another desk's.
* A desk, a board and a slot are `@linear` and borrowed while in use, so none of
  these steps comes after the memory is given back. What their maker wrote is
  known to each thread that is given one.

What it takes from RC11 (ADR 0052):

* A read may see an old value of a word, so `take` reads any value up to the
  newest. An atomic add and a swap read the newest, and an add passes on what
  the value it read told.
* Reading with `acquire` what was stored with `release` tells a thread all that
  the storing thread knew. `knows t` counts the uses of the data that t knows of.
  A thread that knows of all that were writes can read in no race, and one that
  knows of them all can write in none.

Not modelled: that a count of 2^64 numbers starts again.

Trusted: that each function of the module does the step of its name.
tests/orders runs them in every order of three threads.
-/
namespace Handover

abbrev Thread := Nat

/-- Where number n is. Numbers and pens are `@linear`, so each is in one place. -/
inductive Place where
  | undrawn
  | hand (t : Thread)
  | pen (t : Thread)
  | spent

/-- The memory, as RC11 has it. `turn` is the newest value of the turn word, whose
older values can still be read. `carried v` is how many of the writes to the data
a thread knows of once it has read v with `acquire`. -/
structure World where
  next : Nat
  turn : Nat
  place : Nat → Place
  carried : Nat → Nat
  writes : Nat
  knows : Thread → Nat

def set {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i then x else f j

def start (t : Thread) : World :=
  { next := 0, turn := 0, place := fun _ => .undrawn, carried := fun _ => 1,
    writes := 1, knows := fun u => if u = t then 1 else 0 }

inductive Step : World → World → Prop
  /-- `draw`, an `atomic_add relaxed`: every thread gets another number. -/
  | draw (w t) : Step w { w with next := w.next + 1, place := set w.place w.next (.hand t) }
  /-- `take_turn`: an `atomic_load acquire` reads v, which may be an old value, and t
  has number v. -/
  | take (w t v) : w.place v = .hand t → v ≤ w.turn →
      Step w { w with place := set w.place v (.pen t),
                      knows := set w.knows t (max (w.knows t) (w.carried v)) }
  /-- Who has the pen writes the data. -/
  | write (w t v) : w.place v = .pen t →
      Step w { w with writes := w.writes + 1, knows := set w.knows t (w.writes + 1) }
  /-- `end_turn`, an `atomic_store release` of v + 1. -/
  | put (w t v) : w.place v = .pen t →
      Step w { w with place := set w.place v .spent, turn := v + 1,
                      carried := set w.carried (v + 1) (w.knows t) }
  /-- A number goes to another thread. -/
  | pass (w t u v) : w.place v = .hand t →
      Step w { w with place := set w.place v (.hand u) }
  /-- A pen goes to another thread, which then knows what the first one did. -/
  | lend (w t u v) : w.place v = .pen t →
      Step w { w with place := set w.place v (.pen u),
                      knows := set w.knows u (max (w.knows u) (w.knows t)) }
  /-- Threads tell each other things in ways this file does not follow. -/
  | hear (w t u) : Step w { w with knows := set w.knows u (max (w.knows u) (w.knows t)) }

inductive Reach : World → Prop
  | start (t) : Reach (start t)
  | step {a b} : Reach a → Step a b → Reach b

structure Inv (w : World) : Prop where
  drawn : ∀ n, w.place n = .undrawn ↔ w.next ≤ n
  past : ∀ n, w.place n = .spent ↔ n < w.turn
  held : ∀ n t, w.place n = .pen t → n = w.turn ∧ w.knows t = w.writes
  left : (∀ t, w.place w.turn ≠ .pen t) → w.carried w.turn = w.writes
  known : ∀ t, w.knows t ≤ w.writes
  told : ∀ n, n ≤ w.turn → w.carried n ≤ w.writes

theorem inv_start (t) : Inv (start t) := by
  constructor <;> simp [start]
  intro u; split <;> omega

theorem inv_step {a b} (h : Inv a) (s : Step a b) : Inv b := by
  obtain ⟨drawn, past, held, left, known, told⟩ := h
  have h1 := drawn a.next
  have h2 := past a.next
  have h3 := drawn a.turn
  have h4 := past a.turn
  have h5 : a.turn ≤ a.next := by grind
  cases s <;> constructor <;> simp only [set] <;> grind

theorem inv {w} (h : Reach w) : Inv w := by
  induction h with
  | start t => exact inv_start t
  | step _ s ih => exact inv_step ih s

/-- One thread at a time has the data. -/
theorem one_at_a_time {w} (h : Reach w) {m n t u} (a : w.place m = .pen t)
    (b : w.place n = .pen u) : m = n ∧ t = u := by
  have i := inv h
  have := (i.held _ _ a).1
  have := (i.held _ _ b).1
  subst_vars; simp_all

/-- It knows of every write to the data, so it reads the newest and races with none. -/
theorem no_race {w} (h : Reach w) {n t} (a : w.place n = .pen t) :
    w.knows t = w.writes := ((inv h).held _ _ a).2

/-- Nobody waits for ever for nobody: if a number is in hand, then the number whose
turn it is has the pen, or is in hand and its thread can take it now. -/
theorem someone_goes_on {w} (h : Reach w) {n t} (a : w.place n = .hand t) :
    ∃ u, w.place w.turn = .pen u ∨ w.place w.turn = .hand u := by
  obtain ⟨drawn, past, held, left, known, told⟩ := inv h
  have h1 := drawn n
  have h2 := past n
  have h3 := drawn w.turn
  have h4 := past w.turn
  cases e : w.place w.turn <;> simp_all <;> omega

/-- A slot: whose gap it is, if it is empty, and what its word's newest value tells. -/
structure Slot where
  holder : Option Thread
  carried : Nat
  writes : Nat
  knows : Thread → Nat

def Slot.start (t : Thread) : Slot :=
  { holder := none, carried := 1, writes := 1, knows := fun u => if u = t then 1 else 0 }

inductive Slot.Step : Slot → Slot → Prop
  /-- `take`: an `atomic_swap acquire` finds 0, which `put` or the slot's maker wrote. -/
  | take (s t) : s.holder = none →
      Step s { s with holder := some t, knows := set s.knows t (max (s.knows t) s.carried) }
  | write (s t) : s.holder = some t →
      Step s { s with writes := s.writes + 1, knows := set s.knows t (s.writes + 1) }
  /-- `put`, an `atomic_store release` of 0. -/
  | put (s t) : s.holder = some t → Step s { s with holder := none, carried := s.knows t }
  /-- A gap goes to another thread. -/
  | lend (s t u) : s.holder = some t →
      Step s { s with holder := some u, knows := set s.knows u (max (s.knows u) (s.knows t)) }
  | hear (s t u) : Step s { s with knows := set s.knows u (max (s.knows u) (s.knows t)) }

inductive Slot.Reach : Slot → Prop
  | start (t) : Reach (Slot.start t)
  | step {a b} : Reach a → Slot.Step a b → Reach b

structure Slot.Inv (s : Slot) : Prop where
  held : ∀ t, s.holder = some t → s.knows t = s.writes
  left : s.holder = none → s.carried = s.writes
  known : ∀ t, s.knows t ≤ s.writes
  told : s.carried ≤ s.writes

theorem Slot.inv {s} (h : Slot.Reach s) : Slot.Inv s := by
  induction h with
  | start t =>
    constructor <;> simp [Slot.start]
    intro u; split <;> omega
  | step _ st ih =>
    obtain ⟨held, left, known, told⟩ := ih
    cases st <;> constructor <;> simp only [set] <;> grind

/-- Who takes a slot's data knows of every write to it. That one thread at a time has
it is the swap's doing: `holder` is one thread, and `take` needs there to be none. -/
theorem Slot.no_race {s} (h : Slot.Reach s) {t} (a : s.holder = some t) :
    s.knows t = s.writes := (Slot.inv h).held t a

/-! A board: many threads read, one writes. A number is let in to read when every
earlier one has been let in or is done, and to write when every earlier one is done,
so two words count these: `reads` and `writes`. -/

namespace Board

/-- Where number n is: `enter` is between a reader's two steps, `closing` between a writer's. -/
inductive Place where
  | undrawn | hand (t : Thread) | enter (t : Thread) | reading (t : Thread)
  | pen (t : Thread) | closing (t : Thread) | spent
deriving DecidableEq

/-- How many of number m's reads and writes of the data one knows of. -/
abbrev Know := Nat → Nat
def join (a b : Know) : Know := fun m => max (a m) (b m)

structure World where
  next : Nat
  reads : Nat
  writes : Nat
  place : Nat → Place
  wrote : Nat → Bool
  did : Know
  byReads : Nat → Know
  byWrites : Nat → Know
  knows : Thread → Know

def start : World :=
  { next := 0, reads := 0, writes := 0, place := fun _ => .undrawn, wrote := fun _ => false,
    did := fun _ => 0, byReads := fun _ _ => 0, byWrites := fun _ _ => 0, knows := fun _ _ => 0 }

inductive Step : World → World → Prop
  | draw (w t) : Step w { w with next := w.next + 1, place := set w.place w.next (.hand t) }
  /-- `start_read`, first step: an `atomic_load acquire` of `reads`, maybe of an old value. -/
  | seeRead (w t n) : w.place n = .hand t → n ≤ w.reads →
      Step w { w with place := set w.place n (.enter t),
                      knows := set w.knows t (join (w.knows t) (w.byReads n)) }
  /-- `start_read`, second step: an `atomic_add release` lets the next number read. -/
  | letIn (w t n) : w.place n = .enter t →
      Step w { w with place := set w.place n (.reading t), reads := w.reads + 1,
                      byReads := set w.byReads (w.reads + 1) (join (w.byReads w.reads) (w.knows t)) }
  | look (w t n) : w.place n = .reading t →
      Step w { w with did := set w.did n (w.did n + 1),
                      knows := set w.knows t (set (w.knows t) n (w.did n + 1)) }
  /-- `end_read`, an `atomic_add release`. Readers end in any order. -/
  | endRead (w t n) : w.place n = .reading t →
      Step w { w with place := set w.place n .spent, writes := w.writes + 1,
                      byWrites := set w.byWrites (w.writes + 1) (join (w.byWrites w.writes) (w.knows t)) }
  /-- `start_write`: an `atomic_load acquire` of `writes`, maybe of an old value. -/
  | seeWrite (w t n) : w.place n = .hand t → n ≤ w.writes →
      Step w { w with place := set w.place n (.pen t), wrote := set w.wrote n true,
                      knows := set w.knows t (join (w.knows t) (w.byWrites n)) }
  | write (w t n) : w.place n = .pen t →
      Step w { w with did := set w.did n (w.did n + 1),
                      knows := set w.knows t (set (w.knows t) n (w.did n + 1)) }
  /-- `end_write`, first step: an `atomic_add release` to `reads`. -/
  | callReaders (w t n) : w.place n = .pen t →
      Step w { w with place := set w.place n (.closing t), reads := w.reads + 1,
                      byReads := set w.byReads (w.reads + 1) (join (w.byReads w.reads) (w.knows t)) }
  /-- `end_write`, second step: an `atomic_add release` to `writes`. -/
  | callWriter (w t n) : w.place n = .closing t →
      Step w { w with place := set w.place n .spent, writes := w.writes + 1,
                      byWrites := set w.byWrites (w.writes + 1) (join (w.byWrites w.writes) (w.knows t)) }
  /-- Numbers and rights go to other threads, and threads tell each other things. -/
  | pass (w t u n) : w.place n = .hand t → Step w { w with place := set w.place n (.hand u) }
  | lendRead (w t u n) : w.place n = .reading t →
      Step w { w with place := set w.place n (.reading u),
                      knows := set w.knows u (join (w.knows u) (w.knows t)) }
  | lendPen (w t u n) : w.place n = .pen t →
      Step w { w with place := set w.place n (.pen u),
                      knows := set w.knows u (join (w.knows u) (w.knows t)) }
  | hear (w t u) : Step w { w with knows := set w.knows u (join (w.knows u) (w.knows t)) }

inductive Reach : World → Prop
  | start : Reach start
  | step {a b} : Reach a → Step a b → Reach b

/-- How many of the numbers below k are spent. -/
def done (p : Nat → Place) : Nat → Nat
  | 0 => 0
  | k + 1 => done p k + if p k = .spent then 1 else 0

theorem done_le (p k) : done p k ≤ k := by
  induction k with
  | zero => simp [done]
  | succ k ih => simp only [done]; split <;> omega

theorem done_all {p k} (h : done p k = k) : ∀ m, m < k → p m = .spent := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro m hm
    have := done_le p k
    simp only [done] at h
    split at h
    · by_cases e : m = k
      · simp_all
      · exact ih (by omega) m (by omega)
    · omega

theorem done_same {p n x k} (a : p n ≠ .spent) (b : x ≠ .spent) :
    done (set p n x) k = done p k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [done, ih, set]; grind

theorem done_far {p n x k} (a : k ≤ n) : done (set p n x) k = done p k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [done, ih (by omega), set]; grind

theorem done_more {p n k} (a : p n ≠ .spent) (b : n < k) :
    done (set p n .spent) k = done p k + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : n = k
    · subst e; simp only [done, done_far (Nat.le_refl _), set]; simp [a]
    · simp only [done, ih (by omega), set]; grind

structure Inv (w : World) : Prop where
  drawn : ∀ n, w.place n = .undrawn ↔ w.next ≤ n
  low : ∀ n, n < w.reads → w.place n = .spent ∨ (∃ t, w.place n = .reading t) ∨ ∃ t, w.place n = .closing t
  high : ∀ n, w.reads ≤ n → w.place n ≠ .spent ∧ (∀ t, w.place n ≠ .reading t) ∧ ∀ t, w.place n ≠ .closing t
  entering : ∀ n t, w.place n = .enter t → n = w.reads
  writing : ∀ n t, w.place n = .pen t → n = w.reads ∧ w.writes = n
  count : w.writes = done w.place w.reads
  wrote : ∀ n, w.wrote n = true → w.place n = .spent ∨ (∃ t, w.place n = .pen t) ∨ ∃ t, w.place n = .closing t
  writer : ∀ n t, w.place n = .pen t ∨ w.place n = .closing t → w.wrote n = true
  fresh : ∀ n, w.reads ≤ n → (∀ t, w.place n ≠ .pen t) → w.did n = 0
  known : ∀ t m, w.knows t m ≤ w.did m
  toldR : ∀ v m, v ≤ w.reads → w.byReads v m ≤ w.did m
  toldW : ∀ v m, v ≤ w.writes → w.byWrites v m ≤ w.did m
  inside : ∀ n t, w.place n = .enter t ∨ w.place n = .reading t ∨ w.place n = .closing t →
    ∀ m, w.wrote m = true → w.knows t m = w.did m
  own : ∀ n t, w.place n = .reading t → w.knows t n = w.did n
  alone : ∀ n t, w.place n = .pen t → ∀ m, w.knows t m = w.did m
  next_reader : (∀ t, w.place w.reads ≠ .pen t) → ∀ m, w.wrote m = true → w.byReads w.reads m = w.did m
  next_writer : ∀ m, w.place m = .spent → w.byWrites w.writes m = w.did m

theorem ite_at (c : Prop) [Decidable c] (f g : Know) (m) :
    (if c then f else g) m = if c then f m else g m := by split <;> rfl

theorem join_at (a b : Know) (m) : join a b m = max (a m) (b m) := rfl

theorem inv_start : Inv start := by
  constructor <;> simp [start, done]

/-- Who may write finds every number before its own spent. -/
theorem turn {w} (h : Inv w) {n t} (a : w.place n = .hand t) (b : n ≤ w.writes) :
    n = w.reads ∧ n = w.writes ∧ ∀ m, m < n → w.place m = .spent := by
  have c := done_le w.place w.reads
  have d := h.count
  have e : w.reads ≤ n := by
    apply Nat.le_of_not_lt; intro lt
    rcases h.low n lt with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [a] at h
  have f : done w.place w.reads = w.reads := by omega
  refine ⟨by omega, by omega, fun m hm => done_all f m (by omega)⟩

theorem before {w} (h : Inv w) {n t} (a : w.place n = .pen t) : ∀ m, m < n → w.place m = .spent := by
  have c := h.writing n t a
  have d := h.count
  exact fun m hm => done_all (by omega : done w.place w.reads = w.reads) m (by omega)

set_option maxHeartbeats 1000000 in
theorem inv_step {a b} (h : Inv a) (s : Step a b) : Inv b := by
  have n1 := h.drawn a.next
  have n2 := h.drawn a.reads
  have n3 := h.high a.reads (Nat.le_refl _)
  have low := h.low
  have high := h.high
  have who : ∀ m, a.wrote m = true → m < a.reads ∨ ∃ t, a.place m = .pen t := by
    intro m hm
    rcases h.wrote m hm with q | q | ⟨t, q⟩
    · left; apply Nat.lt_of_not_le; intro le; exact (h.high m le).1 q
    · right; exact q
    · left; apply Nat.lt_of_not_le; intro le; exact (h.high m le).2.2 t q
  have bef : ∀ n t, a.place n = .pen t → ∀ m, m < n → a.place m = .spent :=
    fun n t p => before h p
  cases s
  case draw t =>
    have e : a.reads ≤ a.next := by
      apply Nat.le_of_not_lt; intro lt
      have := h.low a.next lt; grind
    have f := done_far (p := a.place) (x := .hand t) e
    obtain ⟨⟩ := h; constructor <;> simp only [set] <;> try grind [set]
  case seeRead t n p q =>
    have e := done_same (p := a.place) (n := n) (x := .enter t) (k := a.reads) (by simp [p]) (by simp)
    have g : n = a.reads := by have := h.low n; grind
    have k : ∀ m, a.wrote m = true → a.byReads a.reads m = a.did m := h.next_reader (by grind)
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case letIn t n p =>
    have g := h.entering n t p
    have e := done_same (p := a.place) (n := n) (x := .reading t) (k := a.reads + 1) (by simp [p]) (by simp)
    have f : done a.place (a.reads + 1) = done a.place a.reads := by simp only [done]; grind
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case look t n p =>
    have g := h.high n
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at] <;> try grind [set]
  case endRead t n p =>
    have g := h.high n
    have e := done_more (p := a.place) (n := n) (k := a.reads) (by simp [p]) (by grind)
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case seeWrite t n p q =>
    have g := turn h p q
    have e := done_same (p := a.place) (n := n) (x := .pen t) (k := a.reads) (by simp [p]) (by simp)
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case write t n p =>
    have g := h.writing n t p
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at] <;> try grind [set]
  case callReaders t n p =>
    have g := h.writing n t p
    have e := done_same (p := a.place) (n := n) (x := .closing t) (k := a.reads + 1) (by simp [p]) (by simp)
    have f : done a.place (a.reads + 1) = done a.place a.reads := by simp only [done]; grind
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case callWriter t n p =>
    have g := h.high n
    have e := done_more (p := a.place) (n := n) (k := a.reads) (by simp [p]) (by grind)
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case pass t u n p =>
    have e := done_same (p := a.place) (n := n) (x := .hand u) (k := a.reads) (by simp [p]) (by simp)
    obtain ⟨⟩ := h; constructor <;> simp only [set] <;> try grind [set]
  case lendRead t u n p =>
    have e := done_same (p := a.place) (n := n) (x := .reading u) (k := a.reads) (by simp [p]) (by simp)
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case lendPen t u n p =>
    have e := done_same (p := a.place) (n := n) (x := .pen u) (k := a.reads) (by simp [p]) (by simp)
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
  case hear t u =>
    obtain ⟨⟩ := h; constructor <;> simp only [set, ite_at, join_at] <;> try grind [set]
theorem inv {w} (h : Reach w) : Inv w := by
  induction h with
  | start => exact inv_start
  | step _ s ih => exact inv_step ih s

/-- While a thread may write, no other reads or writes. -/
theorem writer_alone {w} (h : Reach w) {n t} (a : w.place n = .pen t) :
    ∀ m u, w.place m ≠ .reading u ∧ (w.place m = .pen u → m = n ∧ u = t) := by
  have i := inv h
  have b := before i a
  have c := i.writing n t a
  intro m u
  have d := i.high m
  have e := i.writing m u
  grind

/-- It knows of all that was read and written, so it races with nobody. -/
theorem writer_no_race {w} (h : Reach w) {n t} (a : w.place n = .pen t) :
    ∀ m, w.knows t m = w.did m := (inv h).alone n t a

/-- Who reads knows of all that was written. -/
theorem reader_no_race {w} (h : Reach w) {n t} (a : w.place n = .reading t) :
    ∀ m, w.wrote m = true → w.knows t m = w.did m := (inv h).inside n t (.inr (.inl a))

/-- While a number is in hand, some thread is let in, or the next number may both read
and write. -/
theorem someone_goes_on {w} (h : Reach w) {n t} (a : w.place n = .hand t) :
    (∃ m u, w.place m = .enter u ∨ w.place m = .reading u ∨ w.place m = .pen u ∨
      w.place m = .closing u) ∨
    ∃ u, w.place w.reads = .hand u ∧ w.writes = w.reads := by
  have i := inv h
  have c := i.high w.reads (Nat.le_refl _)
  have d := i.drawn w.reads
  have e := i.drawn n
  have f := i.low n
  by_cases g : ∀ m, m < w.reads → w.place m = .spent
  · have k : ∀ j, j ≤ w.reads → done w.place j = j := by
      intro j; induction j with
      | zero => simp [done]
      | succ j ih => intro hj; simp [done, ih (by omega), g j (by omega)]
    have := i.count
    have := k _ (Nat.le_refl _)
    cases q : w.place w.reads <;> grind
  · have := i.low
    grind

end Board

end Handover
