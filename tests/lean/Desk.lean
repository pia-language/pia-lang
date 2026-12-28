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

/-- Only what this file's code uses: leaving an order out proves less, not more. -/
def Act.acquires : Act → Prop
  | load .acquire _ _ => True
  | swap .acquire _ _ _ => True
  | _ => False

def Act.releases : Act → Prop
  | store .release _ _ => True
  | swap .release _ _ _ => True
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
  first_hb : ∀ w e, e ≠ first w → hb (first w) e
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
  /-- What happens before a write of the same word is a write before it, or read one. -/
  write_write : ∀ a b w v u, (act a).writes = some (w, v) → (act b).writes = some (w, u) →
    hb a b → pos a < pos b
  read_write : ∀ r e w v u, (act r).reads = some (w, v) → (act e).writes = some (w, u) →
    hb r e → pos (rf r) < pos e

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
end Rc11
open Rc11

#print axioms Rc11.Run.no_race
