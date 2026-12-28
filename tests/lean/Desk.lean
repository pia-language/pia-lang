/-
A desk of `Pia.Sync.Handover` (#81), from the memory model up: whichever threads
draw numbers, wait for their turn and give the data back, and however many they
are, no two of them race for what it holds.

There are three parts.

* `Graph` is what RC11 (ADR 0052) says of a run: which write each read saw, the
  order of the writes of a word, and what happens before what. It has only the
  rules that the proof needs.
* `Op.fits` says which steps a call may take. `Run` is a program that uses a desk
  by such calls, each number once and each pen once, as Pia's `@linear` types
  see to. `Run.no_race` is the theorem.
* DeskCalls.lean checks, with `Op.fits`, the steps that the compiled functions
  take: `piac --every-order --calls` writes them down as it runs
  tests/orders/desk.pia in every order.

So a small run stands for all of them: the threads that a program has are not in
`Op.fits`, which reads one call at a time.

What is taken as given: that a call does with other numbers what it does with
those of the test, that a waiting loop's turns which find another number only
load, and that a desk gives out fewer than 2^64 numbers.
-/
namespace Rc11

inductive Order | plain | relaxed | acquire | release | acq_rel | seq_cst
deriving DecidableEq

/-- A step: `w` is the word, and `v`, `old` and `new` its values. `swap` reads and
writes in one, as an atomic add does. `use` reads or writes the data. -/
inductive Act
  | load (o : Order) (w v : Nat)
  | store (o : Order) (w v : Nat)
  | swap (o : Order) (w old new : Nat)
  | use (write : Bool)
  | other
deriving DecidableEq

def Act.reads : Act → Option (Nat × Nat)
  | load _ w v => some (w, v)
  | swap _ w v _ => some (w, v)
  | _ => none

def Act.writes : Act → Option (Nat × Nat)
  | store _ w v => some (w, v)
  | swap _ w _ v => some (w, v)
  | _ => none

/-- Only what the code of these files uses: leaving an order out proves less, not more. -/
def Act.acquires : Act → Prop
  | load .acquire _ _ => True
  | swap .acquire _ _ _ => True
  | swap .acq_rel _ _ _ => True
  | _ => False

def Act.releases : Act → Prop
  | store .release _ _ => True
  | store .seq_cst _ _ => True
  | swap .release _ _ _ => True
  | swap .acq_rel _ _ _ => True
  | _ => False

/-- `b` ends a chain of swaps that starts at the write `a`, each of which read what
the one before it wrote. -/
inductive Leads {E : Type} (act : E → Act) (rf : E → E) (a : E) : E → Prop
  | self : Leads act rf a a
  | swap {b o w old new} : act b = .swap o w old new → Leads act rf a (rf b) → Leads act rf a b

structure Graph where
  E : Type
  act : E → Act
  /-- What happens before what. -/
  hb : E → E → Prop
  trans : ∀ {a b c}, hb a b → hb b c → hb a c
  irrefl : ∀ a, ¬ hb a a
  /-- The write of 0 to each word, before anyone else has the cell. -/
  first : Nat → E
  first_act : ∀ w, act (first w) = .store .relaxed w 0
  first_hb : ∀ w e, (∀ u, e ≠ first u) → hb (first w) e
  /-- The write that a read saw. -/
  rf : E → E
  rf_val : ∀ r x, (act r).reads = some x → (act (rf r)).writes = some x
  /-- A read that acquires comes after each write that releases and leads to the one
  that it saw. -/
  sync : ∀ r e, (act r).acquires → (act e).releases → Leads act rf e (rf r) → hb e r
  /-- Where a write is among those of its word. -/
  pos : E → Nat
  pos_first : ∀ w, pos (first w) = 0
  pos_inj : ∀ a b w v u, (act a).writes = some (w, v) → (act b).writes = some (w, u) → pos a = pos b → a = b
  atomic : ∀ e o w old new, act e = .swap o w old new → pos e = pos (rf e) + 1
  /-- What happens before a write of the same word is a write before it, or read one,
  and a read sees the last write that happens before it, or a later one. -/
  write_write : ∀ a b w v u, (act a).writes = some (w, v) → (act b).writes = some (w, u) →
    hb a b → pos a < pos b
  read_write : ∀ r e w v u, (act r).reads = some (w, v) → (act e).writes = some (w, u) →
    hb r e → pos (rf r) < pos e
  write_read : ∀ e r w v u, (act e).writes = some (w, v) → (act r).reads = some (w, u) →
    hb e r → pos e ≤ pos (rf r)

/-- The steps of a run that matter: `took k` read the number `k` as the turn, and
`put k` wrote the next one. -/
structure Desk (G : Graph) where
  Num : Type
  val : Num → Nat
  drawn : Num → G.E
  drawn_one : ∀ j k, drawn j = drawn k → j = k
  draw_act : ∀ k, G.act (drawn k) = .swap .relaxed 0 (val k) (val k + 1)
  only_draws : ∀ e x, (G.act e).writes = some (0, x) → e = G.first 0 ∨ ∃ k, e = drawn k
  taken : Num → Prop
  took : Num → G.E
  take_act : ∀ k, taken k → G.act (took k) = .load .acquire 1 (val k)
  ended : Num → Prop
  put : Num → G.E
  end_act : ∀ k, ended k → G.act (put k) = .store .release 1 (val k + 1)
  end_taken : ∀ k, ended k → taken k ∧ G.hb (took k) (put k)
  only_ends : ∀ e x, (G.act e).writes = some (1, x) → e = G.first 1 ∨ ∃ k, ended k ∧ e = put k
  use : Num → G.E → Prop
  use_after : ∀ k e, use k e → taken k ∧ G.hb (took k) e
  use_before : ∀ k e, use k e → ended k → G.hb e (put k)

variable {G : Graph} (D : Desk G)

/-- The draws of a desk give 0, 1, 2 and on, in the order of their writes. -/
theorem val_pos (n : Nat) : ∀ k, G.pos (D.drawn k) = n → D.val k + 1 = n := by
  induction n with
  | zero =>
    intro k h
    have := G.atomic _ _ _ _ _ (D.draw_act k); omega
  | succ n ih =>
    intro k h
    have a := G.atomic _ _ _ _ _ (D.draw_act k)
    have r := G.rf_val (D.drawn k) (0, D.val k) (by simp [D.draw_act, Act.reads])
    rcases D.only_draws _ _ r with f | ⟨j, f⟩
    · rw [f] at a r
      simp [G.first_act, Act.writes] at r
      rw [G.pos_first] at a; omega
    · rw [f] at a r
      simp [D.draw_act, Act.writes] at r
      have := ih j (by omega); omega

theorem val_one {j k} (h : D.val j = D.val k) : j = k := by
  have a := val_pos D _ j rfl
  have b := val_pos D _ k rfl
  exact D.drawn_one _ _ (G.pos_inj _ _ 0 _ _
    (by rw [D.draw_act]; rfl) (by rw [D.draw_act]; rfl) (by omega))

/-- Who takes a turn does so after each earlier turn has ended. -/
theorem chain (n : Nat) : ∀ j k, D.taken k → D.val k = D.val j + n + 1 →
    ∃ i, D.val i = D.val j ∧ D.ended i ∧ G.hb (D.put i) (D.took k) := by
  induction n with
  | zero =>
    intro j k t h
    have a := D.take_act k t
    have r := G.rf_val (D.took k) (1, D.val k) (by simp [a, Act.reads])
    rcases D.only_ends _ _ r with f | ⟨i, e, f⟩
    · rw [f] at r; simp [G.first_act, Act.writes] at r; omega
    · have w := D.end_act i e
      have s := G.sync (D.took k) _ (by simp [a, Act.acquires]) (by simp [f, w, Act.releases]) .self
      rw [f] at r s; simp [w, Act.writes] at r
      exact ⟨i, by omega, e, s⟩
  | succ n ih =>
    intro j k t h
    have a := D.take_act k t
    have r := G.rf_val (D.took k) (1, D.val k) (by simp [a, Act.reads])
    rcases D.only_ends _ _ r with f | ⟨i, e, f⟩
    · rw [f] at r; simp [G.first_act, Act.writes] at r; omega
    · have w := D.end_act i e
      have s := G.sync (D.took k) _ (by simp [a, Act.acquires]) (by simp [f, w, Act.releases]) .self
      rw [f] at r s; simp [w, Act.writes] at r
      have ⟨ti, h1⟩ := D.end_taken i e
      have ⟨l, hv, el, h2⟩ := ih j i ti (by omega)
      exact ⟨l, hv, el, G.trans h2 (G.trans h1 s)⟩

theorem ordered {j k a b} (ha : D.use j a) (hb : D.use k b) (lt : D.val j < D.val k) :
    G.hb a b := by
  have ⟨tk, hk⟩ := D.use_after k b hb
  have ⟨i, hv, e, h⟩ := chain D (D.val k - D.val j - 1) j k tk (by omega)
  obtain rfl := val_one D hv
  exact G.trans (D.use_before _ a ha e) (G.trans h hk)

/-- What is done with one number comes before or after what is done with another. -/
theorem Desk.no_race {j k a b} (ha : D.use j a) (hb : D.use k b) (ne : j ≠ k) :
    G.hb a b ∨ G.hb b a := by
  rcases Nat.lt_trichotomy (D.val j) (D.val k) with h | h | h
  · exact .inl (ordered D ha hb h)
  · exact absurd (val_one D h) ne
  · exact .inr (ordered D hb ha h)

/-! The code -/

/-- Whether it touches the data, or something this file does not follow. -/
def Act.isUse : Act → Bool
  | use _ => true
  | other => true
  | _ => false

/-- What a call does: `n` is the number it returns or is given. -/
inductive Op
  | draw (n : Nat)
  | look
  | take (n : Nat)
  | put (n : Nat)
deriving DecidableEq

def Op.fits : Op → List Act → Prop
  | draw n, t => t = [.swap .relaxed 0 n (n + 1)]
  | look, t => ∀ i : Fin t.length, t[i].writes = none ∧ t[i].isUse = false
  | take n, t =>
      (∃ i : Fin t.length, t[i] = .load .acquire 1 n ∧
        ∀ j : Fin t.length, t[j].isUse = true → i < j) ∧
      ∀ j : Fin t.length, t[j].writes = none
  | put n, t =>
      ∃ i : Fin t.length, t[i] = .store .release 1 (n + 1) ∧
        (∀ j : Fin t.length, t[j].isUse = true → j < i) ∧
        ∀ j : Fin t.length, t[j].writes ≠ none → j = i

instance (o : Op) (t : List Act) : Decidable (o.fits t) := by
  cases o <;> (simp only [Op.fits]; infer_instance)

/-- A run of a program, by any number of threads, that uses a desk only by its
functions. A number and a pen are `@linear`: each number that a call of `draw`
returned is given to one `take` at most, and the pen of that to one `put`. -/
structure Run (G : Graph) where
  Call : Type
  op : Call → Op
  trace : Call → List Act
  fits : ∀ c, (op c).fits (trace c)
  ev : (c : Call) → Fin (trace c).length → G.E
  ev_act : ∀ c i, G.act (ev c i) = (trace c)[i]
  ev_one : ∀ c d i j, ev c i = ev d j → c = d
  po : ∀ c i j, i < j → G.hb (ev c i) (ev c j)
  /-- Nothing else writes the words, or uses the data. -/
  words : ∀ e x, (G.act e).writes = some x → e = G.first x.1 ∨ ∃ c i, e = ev c i
  uses : ∀ e, (G.act e).isUse = true → ∃ c i, e = ev c i
  Num : Type
  val : Num → Nat
  draw : Num → Call
  draw_op : ∀ k, op (draw k) = .draw (val k)
  draw_one : ∀ j k, draw j = draw k → j = k
  draw_all : ∀ c n, op c = .draw n → ∃ k, c = draw k
  taken : Num → Prop
  take : Num → Call
  take_op : ∀ k, taken k → op (take k) = .take (val k)
  take_all : ∀ c n, op c = .take n → ∃ k, taken k ∧ c = take k
  ended : Num → Prop
  put : Num → Call
  put_op : ∀ k, ended k → op (put k) = .put (val k)
  put_all : ∀ c n, op c = .put n → ∃ k, ended k ∧ c = put k
  put_after : ∀ k, ended k → taken k ∧ ∀ i j, G.hb (ev (take k) i) (ev (put k) j)

namespace Run
variable {G : Graph} (R : Run G)

theorem draw_ev (k) : ∃ e, G.act e = .swap .relaxed 0 (R.val k) (R.val k + 1) ∧
    ∀ i, R.ev (R.draw k) i = e := by
  have f := R.fits (R.draw k)
  rw [R.draw_op] at f
  have f : R.trace (R.draw k) = _ := f
  have l : (R.trace (R.draw k)).length = 1 := by simp [f]
  refine ⟨R.ev (R.draw k) ⟨0, by omega⟩, ?_, ?_⟩
  · rw [R.ev_act]; simp [f]
  · intro i; exact congrArg _ (Fin.ext (by have := i.isLt; simp only; omega))

theorem take_ev (k) (t : R.taken k) : ∃ i, G.act (R.ev (R.take k) i) = .load .acquire 1 (R.val k) ∧
    ∀ j, (G.act (R.ev (R.take k) j)).isUse = true → G.hb (R.ev (R.take k) i) (R.ev (R.take k) j) := by
  have f := R.fits (R.take k)
  rw [R.take_op k t] at f
  obtain ⟨⟨i, h, u⟩, _⟩ := f
  exact ⟨i, by rw [R.ev_act, h], fun j hj => R.po _ _ _ (u j (by rwa [R.ev_act] at hj))⟩

theorem put_ev (k) (t : R.ended k) : ∃ i, G.act (R.ev (R.put k) i) = .store .release 1 (R.val k + 1) ∧
    (∀ j, (G.act (R.ev (R.put k) j)).isUse = true → G.hb (R.ev (R.put k) j) (R.ev (R.put k) i)) ∧
    ∀ j, (G.act (R.ev (R.put k) j)).writes ≠ none → j = i := by
  have f := R.fits (R.put k)
  rw [R.put_op k t] at f
  obtain ⟨i, h, u, w⟩ := f
  exact ⟨i, by rw [R.ev_act, h], fun j hj => R.po _ _ _ (u j (by rwa [R.ev_act] at hj)),
    fun j hj => w j (by rwa [R.ev_act] at hj)⟩

/-- What writes a word is a call of `draw`, or of `put`. -/
theorem writer (c i x) (h : (G.act (R.ev c i)).writes = some x) :
    (∃ k, c = R.draw k ∧ x.1 = 0) ∨ (∃ k, R.ended k ∧ c = R.put k ∧ x.1 = 1) := by
  have f := R.fits c
  rw [R.ev_act] at h
  cases o : R.op c with
  | draw n =>
    obtain ⟨k, rfl⟩ := R.draw_all c n o
    have ⟨e, a, all⟩ := R.draw_ev k
    rw [← R.ev_act, all, a] at h
    simp only [Act.writes, Option.some.injEq] at h
    exact .inl ⟨k, rfl, by rw [← h]⟩
  | look => rw [o] at f; have := (f i).1; rw [this] at h; cases h
  | take n => rw [o] at f; have := f.2 i; rw [this] at h; cases h
  | put n =>
    obtain ⟨k, t, rfl⟩ := R.put_all c n o
    have ⟨j, a, _, one⟩ := R.put_ev k t
    have := one i (by rw [R.ev_act, h]; simp)
    subst this
    rw [← R.ev_act, a] at h
    simp only [Act.writes, Option.some.injEq] at h
    exact .inr ⟨k, t, rfl, by rw [← h]⟩

open Classical in
noncomputable def desk : Desk G where
  Num := R.Num
  val := R.val
  drawn k := (R.draw_ev k).choose
  drawn_one j k h := by
    have a := (R.draw_ev j).choose_spec.2
    have b := (R.draw_ev k).choose_spec.2
    have l (k) : 0 < (R.trace (R.draw k)).length := by
      have f := R.fits (R.draw k)
      rw [R.draw_op] at f
      have f : R.trace (R.draw k) = _ := f
      simp [f]
    exact R.draw_one _ _ (R.ev_one _ _ _ _ ((a ⟨0, l j⟩).trans (h.trans (b ⟨0, l k⟩).symm)))
  draw_act k := (R.draw_ev k).choose_spec.1
  only_draws e x h := by
    rcases R.words e _ h with f | ⟨c, i, rfl⟩
    · exact .inl f
    · rcases R.writer c i _ h with ⟨k, rfl, _⟩ | ⟨_, _, _, w⟩
      · exact .inr ⟨k, (R.draw_ev k).choose_spec.2 i⟩
      · cases w
  taken := R.taken
  took k := if t : R.taken k then R.ev (R.take k) (R.take_ev k t).choose else G.first 0
  take_act k t := by simp only [t, dite_true]; exact (R.take_ev k t).choose_spec.1
  ended := R.ended
  put k := if t : R.ended k then R.ev (R.put k) (R.put_ev k t).choose else G.first 0
  end_act k t := by simp only [t, dite_true]; exact (R.put_ev k t).choose_spec.1
  end_taken k t := by
    have ⟨tk, h⟩ := R.put_after k t
    refine ⟨tk, ?_⟩
    simp only [t, tk, dite_true]; exact h _ _
  only_ends e x h := by
    rcases R.words e _ h with f | ⟨c, i, rfl⟩
    · exact .inl f
    · rcases R.writer c i _ h with ⟨_, _, w⟩ | ⟨k, t, rfl, _⟩
      · cases w
      · refine .inr ⟨k, t, ?_⟩
        simp only [t, dite_true]
        rw [(R.put_ev k t).choose_spec.2.2 i (by rw [h]; simp)]
  use k e := (R.taken k ∧ ∃ i, e = R.ev (R.take k) i ∧ (G.act e).isUse = true) ∨
    (R.ended k ∧ ∃ i, e = R.ev (R.put k) i ∧ (G.act e).isUse = true)
  use_after k e u := by
    rcases u with ⟨t, i, rfl, u⟩ | ⟨t, i, rfl, u⟩
    · refine ⟨t, ?_⟩
      simp only [t, dite_true]; exact (R.take_ev k t).choose_spec.2 i u
    · have ⟨tk, h⟩ := R.put_after k t
      refine ⟨tk, ?_⟩
      simp only [tk, dite_true]; exact h _ _
  use_before k e u t := by
    simp only [t, dite_true]
    rcases u with ⟨_, i, rfl, u⟩ | ⟨_, i, rfl, u⟩
    · exact (R.put_after k t).2 _ _
    · exact (R.put_ev k t).choose_spec.2.1 i u

include R in
/-- Any two uses of what a desk holds come one after the other, whichever threads
make them and however many there are. -/
theorem no_race {a b} (ha : (G.act a).isUse = true) (hb : (G.act b).isUse = true) :
    a = b ∨ G.hb a b ∨ G.hb b a := by
  have owner (e) (h : (G.act e).isUse = true) : ∃ k, R.desk.use k e := by
    obtain ⟨c, i, rfl⟩ := R.uses e h
    have f := R.fits c
    cases o : R.op c with
    | draw n =>
      obtain ⟨k, rfl⟩ := R.draw_all c n o
      have ⟨e, a, all⟩ := R.draw_ev k
      rw [all, a] at h; cases h
    | look => rw [o] at f; have := (f i).2; rw [R.ev_act] at h; rw [this] at h; cases h
    | take n =>
      obtain ⟨k, t, rfl⟩ := R.take_all c n o
      exact ⟨k, .inl ⟨t, i, rfl, h⟩⟩
    | put n =>
      obtain ⟨k, t, rfl⟩ := R.put_all c n o
      exact ⟨k, .inr ⟨t, i, rfl, h⟩⟩
  obtain ⟨j, uj⟩ := owner a ha
  obtain ⟨k, uk⟩ := owner b hb
  by_cases e : j = k
  · subst e
    rcases uj with ⟨_, i, rfl, _⟩ | ⟨t, i, rfl, _⟩ <;>
    rcases uk with ⟨_, i', rfl, _⟩ | ⟨t', i', rfl, _⟩
    · rcases Nat.lt_trichotomy i i' with h | h | h
      · exact .inr (.inl (R.po _ _ _ h))
      · exact .inl (by rw [Fin.ext h])
      · exact .inr (.inr (R.po _ _ _ h))
    · exact .inr (.inl ((R.put_after _ t').2 _ _))
    · exact .inr (.inr ((R.put_after _ t).2 _ _))
    · rcases Nat.lt_trichotomy i i' with h | h | h
      · exact .inr (.inl (R.po _ _ _ h))
      · exact .inl (by rw [Fin.ext h])
      · exact .inr (.inr (R.po _ _ _ h))
  · exact .inr (R.desk.no_race uj uk e)

end Run

/-! The rules leave room for real runs: were they to contradict each other, all of
the above would hold of nothing. A list of steps, taken one after the other, is a
`Graph` when each read is of what was written last. `Run.possible` has two threads
at a desk, and the files that follow this one have a run each. -/

/-- The last step before `i` that writes the word that `i` reads or writes. -/
def lastWrite (l : List Act) (i : Fin l.length) : Option (Fin l.length) :=
  let word (a : Act) := (a.reads.or a.writes).map Prod.fst
  (List.finRange l.length).reverse.find? fun j =>
    decide (j < i) && l[j].writes.isSome && word l[j] == word l[i]

/-- Which write of its word it is. -/
def countWrites (l : List Act) (i : Fin l.length) : Nat :=
  match l[i].writes with
  | none => 0
  | some x => ((List.finRange l.length).filter fun j =>
      decide (j ≤ i) && l[j].writes.map Prod.fst == some x.1).length

def lastPos (l : List Act) (i : Fin l.length) : Nat :=
  match lastWrite l i with
  | none => 0
  | some j => countWrites l j

/-- What `Graph.ofList` needs of the list, which `decide` finds. -/
structure Coherent (l : List Act) : Prop where
  val : ∀ i : Fin l.length, ∀ x ∈ l[i].reads, match lastWrite l i with
    | none => x.2 = 0
    | some j => l[j].writes = some x ∧ j < i
  some_pos : ∀ i : Fin l.length, l[i].writes.isSome → 0 < countWrites l i
  grows : ∀ i j : Fin l.length, i < j → l[i].writes.isSome →
    l[i].writes.map Prod.fst = l[j].writes.map Prod.fst → countWrites l i < countWrites l j
  swaps : ∀ i : Fin l.length, l[i].reads.isSome → l[i].writes.isSome →
    countWrites l i = lastPos l i + 1
  after : ∀ i j : Fin l.length, i < j → l[i].reads.isSome →
    l[i].reads.map Prod.fst = l[j].writes.map Prod.fst → lastPos l i < countWrites l j
  before : ∀ i j : Fin l.length, i < j → l[i].writes.isSome →
    l[i].writes.map Prod.fst = l[j].reads.map Prod.fst → countWrites l i ≤ lastPos l j

namespace OfList
variable {l : List Act}

/-- The first writes, one for each word, and then the steps. -/
def act (l : List Act) : Nat ⊕ Fin l.length → Act
  | .inl w => .store .relaxed w 0
  | .inr i => l[i]

def hb (l : List Act) : Nat ⊕ Fin l.length → Nat ⊕ Fin l.length → Prop
  | .inl _, .inr _ => True
  | .inr i, .inr j => i < j
  | _, .inl _ => False

def rf (l : List Act) : Nat ⊕ Fin l.length → Nat ⊕ Fin l.length
  | .inl w => .inl w
  | .inr i => match lastWrite l i with
    | none => .inl (((l[i].reads).map Prod.fst).getD 0)
    | some j => .inr j

def pos (l : List Act) : Nat ⊕ Fin l.length → Nat
  | .inl _ => 0
  | .inr i => countWrites l i

theorem trans {a b c} : hb l a b → hb l b c → hb l a c := by
  cases a <;> cases b <;> cases c <;> simp [hb]
  exact Nat.lt_trans

theorem pos_rf (i) : pos l (rf l (.inr i)) = lastPos l i := by
  simp only [rf, lastPos]; split <;> rfl

theorem rf_before (h : Coherent l) (i x) (r : l[i].reads = some x) :
    hb l (rf l (.inr i)) (.inr i) := by
  have v := h.val i x r
  simp only [rf]
  split <;> rename_i q
  · trivial
  · rw [q] at v; exact v.2

theorem leads (h : Coherent l) {a b} (d : Leads (act l) (rf l) a b) : a = b ∨ hb l a b := by
  induction d with
  | self => exact .inl rfl
  | @swap b o w old new q _ ih =>
    right
    cases b with
    | inl _ => cases q
    | inr i =>
      have := rf_before h i (w, old) (by simp only [act] at q; rw [q]; rfl)
      rcases ih with e | ih
      · rw [e]; exact this
      · exact trans ih this

end OfList

open OfList in
def Graph.ofList (l : List Act) (h : Coherent l) : Graph where
  E := Nat ⊕ Fin l.length
  act := OfList.act l
  hb := OfList.hb l
  trans := OfList.trans
  irrefl a := by cases a <;> simp [OfList.hb]
  first := .inl
  first_act _ := rfl
  first_hb w e q := by
    cases e with
    | inl u => exact absurd rfl (q u)
    | inr i => trivial
  rf := OfList.rf l
  rf_val r x q := by
    cases r with
    | inl w => cases q
    | inr i =>
      have q : l[i].reads = some x := q
      have v := h.val i x q
      simp only [OfList.rf]
      split <;> rename_i z <;> rw [z] at v
      · have v : x.2 = 0 := v
        simp only [OfList.act, q, Act.writes, Option.map_some, Option.getD_some]
        rw [← v]
      · exact v.1
  sync r e a b d := by
    cases r with
    | inl w => exact a.elim
    | inr i =>
      have ⟨x, q⟩ : ∃ x, l[i].reads = some x := by
        have a : l[i].acquires := a
        revert a; cases l[i] <;> simp [Act.acquires, Act.reads]
      have := rf_before h i x q
      rcases leads h d with e | e
      · rw [e]; exact this
      · exact OfList.trans e this
  pos := OfList.pos l
  pos_first _ := rfl
  pos_inj a b w v u p q e := by
    cases a <;> cases b
    · simp only [OfList.act, Act.writes, Option.some.injEq, Prod.mk.injEq] at p q
      rw [p.1, q.1]
    · rename_i i
      have := h.some_pos i (by rw [show l[i].writes = _ from q]; rfl)
      simp only [OfList.pos] at e; omega
    · rename_i i _
      have := h.some_pos i (by rw [show l[i].writes = _ from p]; rfl)
      simp only [OfList.pos] at e; omega
    · rename_i i j
      have p : l[i].writes = _ := p
      have q : l[j].writes = _ := q
      simp only [OfList.pos] at e
      rcases Nat.lt_trichotomy i j with s | s | s
      · have := h.grows i j s (by rw [p]; rfl) (by rw [p, q]; rfl); omega
      · rw [Fin.ext s]
      · have := h.grows j i s (by rw [q]; rfl) (by rw [p, q]; rfl); omega
  atomic e o w old new q := by
    cases e with
    | inl _ => cases q
    | inr i =>
      have q : l[i] = _ := q
      rw [pos_rf]
      exact h.swaps i (by rw [q]; rfl) (by rw [q]; rfl)
  write_write a b w v u p q s := by
    cases a <;> cases b
    · exact s.elim
    · rename_i j
      exact h.some_pos j (by rw [show l[j].writes = _ from q]; rfl)
    · exact s.elim
    · rename_i i j
      have p : l[i].writes = _ := p
      have q : l[j].writes = _ := q
      exact h.grows i j s (by rw [p]; rfl) (by rw [p, q]; rfl)
  read_write r e w v u p q s := by
    cases r <;> cases e
    · exact s.elim
    · cases p
    · exact s.elim
    · rename_i i j
      have p : l[i].reads = _ := p
      have q : l[j].writes = _ := q
      rw [pos_rf]
      exact h.after i j s (by rw [p]; rfl) (by rw [p, q]; rfl)
  write_read e r w v u p q s := by
    cases e <;> cases r
    · exact s.elim
    · exact Nat.zero_le _
    · exact s.elim
    · rename_i i j
      have p : l[i].writes = _ := p
      have q : l[j].reads = _ := q
      rw [pos_rf]
      exact h.before i j s (by rw [p]; rfl) (by rw [p, q]; rfl)

/-- Where the steps of call `c` start when the calls `ts` run one after the other. -/
def start (ts : List (List Act)) (c : Nat) : Nat := ((ts.take c).map List.length).sum

/-- What `decide` finds of such calls. -/
structure Laid (ts : List (List Act)) : Prop where
  steps : ∀ c : Fin ts.length, ∀ i : Fin ts[c].length, ts.flatten[start ts c + i]? = some ts[c][i]
  one : ∀ c d : Fin ts.length, ∀ (i : Fin ts[c].length) (j : Fin ts[d].length),
    start ts c + i = start ts d + j → c = d
  all : ∀ k : Fin ts.flatten.length, ∃ c : Fin ts.length, ∃ i : Fin ts[c].length, k.val = start ts c + i
  next : ∀ c d : Fin ts.length, c < d → ∀ i : Fin ts[c].length, start ts c + i < start ts d

namespace Laid
variable {ts : List (List Act)} (h : Laid ts) (k : Coherent ts.flatten)

def ev (c : Fin ts.length) (i : Fin ts[c].length) : (Graph.ofList ts.flatten k).E :=
  .inr ⟨start ts c + i, (List.getElem?_eq_some_iff.mp (h.steps c i)).1⟩

theorem ev_act (c i) : (Graph.ofList ts.flatten k).act (h.ev k c i) = ts[c][i] :=
  (List.getElem?_eq_some_iff.mp (h.steps c i)).2

theorem ev_one (c d i j) (e : h.ev k c i = h.ev k d j) : c = d := by
  exact h.one c d i j (Fin.mk.inj (Sum.inr.inj e))

theorem po (c i j) (l : i < j) : (Graph.ofList ts.flatten k).hb (h.ev k c i) (h.ev k c j) :=
  Nat.add_lt_add_left l _

theorem calls (c d i j) (l : c < d) : (Graph.ofList ts.flatten k).hb (h.ev k c i) (h.ev k d j) :=
  Nat.lt_of_lt_of_le (h.next c d l i) (Nat.le_add_right _ _)

theorem is_ev (e : Fin ts.flatten.length) : ∃ c i, (.inr e : (Graph.ofList ts.flatten k).E) = h.ev k c i := by
  have ⟨c, i, q⟩ := h.all e
  exact ⟨c, i, congrArg Sum.inr (Fin.ext q)⟩

theorem words (e x) (w : ((Graph.ofList ts.flatten k).act e).writes = some x) :
    e = (Graph.ofList ts.flatten k).first x.1 ∨ ∃ c i, e = h.ev k c i := by
  cases e with
  | inl u =>
    have w : some (u, 0) = some x := w
    simp only [Option.some.injEq] at w
    exact .inl (by rw [← w]; rfl)
  | inr e => exact .inr (h.is_ev k e)

theorem uses (e) (w : ((Graph.ofList ts.flatten k).act e).isUse = true) : ∃ c i, e = h.ev k c i := by
  cases e with
  | inl u => cases w
  | inr e => exact h.is_ev k e

end Laid

instance (l : List Act) (i : Fin l.length) (x : Nat × Nat) : Decidable (match lastWrite l i with
    | none => x.2 = 0
    | some j => l[j].writes = some x ∧ j < i) := by
  split <;> infer_instance

instance (l : List Act) : Decidable (Coherent l) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance (ts : List (List Act)) : Decidable (Laid ts) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- Two threads draw a number, and then have their turns. -/
def twoTurns : List (Op × List Act) := [
  (.draw 0, [.swap .relaxed 0 0 1]),
  (.draw 1, [.swap .relaxed 0 1 2]),
  (.take 0, [.load .acquire 1 0, .use false]),
  (.put 0, [.use true, .store .release 1 1]),
  (.take 1, [.load .acquire 1 1, .use false]),
  (.put 1, [.use true, .store .release 1 2])]

theorem Run.possible : ∃ (G : Graph) (R : Run G), ∃ j k, R.ended j ∧ R.ended k ∧ j ≠ k := by
  have k : Coherent (twoTurns.map Prod.snd).flatten := by decide
  have h : Laid (twoTurns.map Prod.snd) := by decide
  refine ⟨Graph.ofList _ k, {
    Call := Fin (twoTurns.map Prod.snd).length
    op := fun c => (twoTurns.map Prod.fst)[c]
    trace := fun c => (twoTurns.map Prod.snd)[c]
    fits := by decide
    ev := h.ev k, ev_act := h.ev_act k, ev_one := h.ev_one k, po := h.po k
    words := h.words k, uses := h.uses k
    Num := Fin 2
    val := Fin.val
    draw := fun n => if n = 0 then (0 : Fin 6) else (1 : Fin 6)
    draw_op := by decide
    draw_one := by decide
    draw_all := ?_
    taken := fun _ => True
    take := fun n => if n = 0 then (2 : Fin 6) else (4 : Fin 6)
    take_op := by decide
    take_all := ?_
    ended := fun _ => True
    put := fun n => if n = 0 then (3 : Fin 6) else (5 : Fin 6)
    put_op := by decide
    put_all := ?_
    put_after := fun n _ => ⟨trivial, fun i j => h.calls k _ _ i j ?_⟩ },
    (0 : Fin 2), (1 : Fin 2), trivial, trivial, (by decide : (0 : Fin 2) ≠ 1)⟩
  all_goals first
    | (intro c n; revert c; intro (c : Fin 6) e
       rcases c with ⟨_ | _ | _ | _ | _ | _ | c, l⟩ <;> first
         | cases e; done
         | exact ⟨0, rfl⟩
         | exact ⟨1, rfl⟩
         | exact ⟨0, trivial, rfl⟩
         | exact ⟨1, trivial, rfl⟩
         | omega)
    | (revert n; decide)

end Rc11
open Rc11

#print axioms Rc11.Run.no_race
#print axioms Rc11.Run.possible
