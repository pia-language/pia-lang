/-
That a module's state has its invariant whenever code opens it
(tools/pia-check/Lasting.pia, ADR 0122).

`World` is what each state has. A program starts it as the functions that the
core file names give it, `begun`, and then takes steps: a read, or a call that
is passed some of the states, leaves the others alone and keeps the promise that
its contract makes of what it leaves (`Step`). `Reach` has each world that such
a run comes to, so each that a function may find when it opens a state.

A fact is a term over the states, and a promise is one over a call's buffers.
`Mirrors` is the checker's comparison of the two: the same operators over the
same constants, down to a buffer that is the state. `lasting_sound` is the rule:
where the start promises the fact, and each step that is passed a state of the
fact's group does too, the fact holds in every world of a run.

`start_needed`, `use_needed` and `group_needed` are what it does not do
without: the promise of the start, that of each call which may write, and that
the calls looked at are those that take any state the fact reads, not only one
of them. `open_needed` is why the fact has to read a state as it was when it was
opened: after a call that comes later in the same function, it may be another.
-/
namespace Pia.Lasting

abbrev World := Nat → Nat

/-- A term over buffers: states in a fact, what a call leaves in a promise. -/
inductive Term
  | lit (n : Nat)
  | buffer (b : Nat)
  | one (f : Nat) (a : Term)
  | two (f : Nat) (a b : Term)

/-- What the operators and the functions of a theory mean. -/
structure Means where
  one : Nat → Nat → Nat
  two : Nat → Nat → Nat → Nat

def Term.eval (m : Means) (w : Nat → Nat) : Term → Nat
  | .lit n => n
  | .buffer b => w b
  | .one f a => m.one f (a.eval m w)
  | .two f a b => m.two f (a.eval m w) (b.eval m w)

def Term.reads (s : Nat) : Term → Prop
  | .lit _ => False
  | .buffer b => b = s
  | .one _ a => a.reads s
  | .two _ a b => a.reads s ∨ b.reads s

/-- The promise `p` says of buffers what the fact `q` does of the states that
they are, by `is`. -/
inductive Mirrors (is : Nat → Option Nat) : Term → Term → Prop
  | lit {n} : Mirrors is (.lit n) (.lit n)
  | buffer {i s} : is i = some s → Mirrors is (.buffer i) (.buffer s)
  | one {f a b} : Mirrors is a b → Mirrors is (.one f a) (.one f b)
  | two {f a b c d} : Mirrors is a b → Mirrors is c d → Mirrors is (.two f a c) (.two f b d)

/-- A call: which state each of its buffers is, and what it promises of what it
leaves. -/
structure Call where
  is : Nat → Option Nat
  promise : Term

inductive Op
  | read
  | call (c : Call)

/-- `left` is what a call leaves in its buffers. -/
def Step (m : Means) (w w' : World) : Op → Prop
  | .read => w' = w
  | .call c => (∀ s, (∀ i, c.is i ≠ some s) → w' s = w s) ∧
      ∃ left : Nat → Nat, (∀ i s, c.is i = some s → left i = w' s) ∧ c.promise.eval m left = 1

/-- The worlds of a run of code with the operations `ops`. `start` is a call that
gives what the states start as. -/
inductive Reach (m : Means) (start : World → Prop) (ops : Op → Prop) : World → Prop
  | start {w} : start w → Reach m start ops w
  | step {w w' o} : Reach m start ops w → ops o → Step m w w' o → Reach m start ops w'

/-- The states start as what a function gives, which keeps its promise. -/
def Begun (m : Means) (c : Call) (w : World) : Prop :=
  ∃ left : Nat → Nat, (∀ i s, c.is i = some s → left i = w s) ∧ c.promise.eval m left = 1

/-- The checker's `quiet`: an operation that is passed a state of the fact
promises the fact. -/
def Quiet (fact : Term) : Op → Prop
  | .read => True
  | .call c => (∃ i s, c.is i = some s ∧ fact.reads s) → Mirrors c.is c.promise fact

theorem mirrors_eval {m : Means} {is : Nat → Option Nat} {left : Nat → Nat} {w : World}
    (h : ∀ i s, is i = some s → left i = w s) {p q : Term} (e : Mirrors is p q) :
    p.eval m left = q.eval m w := by
  induction e with
  | lit => rfl
  | buffer hi => exact h _ _ hi
  | one _ ih => simp only [Term.eval, ih]
  | two _ _ iha ihb => simp only [Term.eval, iha, ihb]

theorem same_eval {m : Means} {w w' : World} (t : Term) (h : ∀ s, t.reads s → w' s = w s) :
    t.eval m w' = t.eval m w := by
  induction t with
  | lit => rfl
  | buffer b => exact h b rfl
  | one f a ih => simp only [Term.eval, ih h]
  | two f a b iha ihb =>
    simp only [Term.eval, iha fun s r => h s (.inl r), ihb fun s r => h s (.inr r)]

theorem lasting_sound {m : Means} {fact : Term} {begin_ : Call} {ops : Op → Prop}
    (starts : Mirrors begin_.is begin_.promise fact) (steady : ∀ o, ops o → Quiet fact o)
    {w : World} (r : Reach m (Begun m begin_) ops w) : fact.eval m w = 1 := by
  induction r with
  | start h =>
    obtain ⟨left, same, kept⟩ := h
    rw [← mirrors_eval same starts]; exact kept
  | @step w w' o _ mem s ih =>
    cases o with
    | read => rw [show w' = w from s]; exact ih
    | call c =>
      obtain ⟨others, left, same, kept⟩ := s
      by_cases u : ∃ i s, c.is i = some s ∧ fact.reads s
      · rw [← mirrors_eval same (steady _ mem u)]; exact kept
      · rw [same_eval fact fun s r => others s fun i hi => u ⟨i, s, hi, r⟩]; exact ih

/-- Operator 0 of two is `=`, and the others are `≤`, as 1 or 0. -/
def plain : Means :=
  ⟨fun _ a => a, fun f a b => if (if f = 0 then a = b else a ≤ b) then 1 else 0⟩

/-- State 0 is 7. -/
def seven : Term := .two 0 (.buffer 0) (.lit 7)

def onto (s : Nat) : Nat → Option Nat := fun i => if i = 0 then some s else none

theorem onto_only {s i t : Nat} (h : onto s i = some t) : t = s := by
  unfold onto at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- A call that promises nothing of its one buffer, the state s. -/
def loose (s : Nat) : Call := ⟨onto s, .lit 1⟩

/-- Every call keeps the fact, but it does not hold at the start. -/
theorem start_needed : ∃ (begin_ : Call) (ops : Op → Prop) (w : World),
    (∀ o, ops o → Quiet seven o) ∧ Reach plain (Begun plain begin_) ops w ∧
    seven.eval plain w ≠ 1 :=
  ⟨loose 0, fun _ => False, fun _ => 0, fun _ h => h.elim,
    .start ⟨fun _ => 0, fun _ _ _ => rfl, rfl⟩, by decide⟩

/-- The fact holds at the start, but a call does not promise it. -/
theorem use_needed : ∃ (begin_ : Call) (ops : Op → Prop) (w : World),
    Mirrors begin_.is begin_.promise seven ∧ Reach plain (Begun plain begin_) ops w ∧
    seven.eval plain w ≠ 1 := by
  refine ⟨⟨onto 0, seven⟩, fun o => o = .call (loose 0), fun s => if s = 0 then 0 else 7,
    .two (.buffer rfl) .lit, ?_, by decide⟩
  exact .step (w := fun _ => 7) (.start ⟨fun _ => 7, fun _ _ _ => rfl, rfl⟩) rfl
    ⟨fun s h => ite_eq_right (by intro e; exact h 0 (by rw [e]; rfl)), fun _ => 0,
      fun i s h => by rw [onto_only h]; rfl, rfl⟩

/-- States 0 and 1 are the same. -/
def alike : Term := .two 0 (.buffer 0) (.buffer 1)

/-- Every call that takes state 0 promises the fact, but one takes state 1. -/
theorem group_needed : ∃ (begin_ : Call) (ops : Op → Prop) (w : World),
    Mirrors begin_.is begin_.promise alike ∧
    (∀ c, ops (.call c) → (∃ i, c.is i = some 0) → Mirrors c.is c.promise alike) ∧
    Reach plain (Begun plain begin_) ops w ∧ alike.eval plain w ≠ 1 := by
  refine ⟨⟨some, alike⟩, fun o => o = .call (loose 1), fun s => if s = 1 then 0 else 7,
    .two (.buffer rfl) (.buffer rfl), ?_, ?_, by decide⟩
  · intro c h ⟨i, hi⟩
    cases h
    exact absurd (onto_only hi) (by decide)
  · exact .step (w := fun _ => 7) (.start ⟨fun _ => 7, fun _ _ h => by cases h; rfl, rfl⟩) rfl
      ⟨fun s h => ite_eq_right (by intro e; exact h 0 (by rw [e]; rfl)), fun _ => 0,
        fun i s h => by rw [onto_only h]; rfl, rfl⟩

/-- State 0 is no more than 9. -/
def small : Term := .two 1 (.buffer 0) (.lit 9)

/-- A call that keeps the fact may still leave another number in the state, so
what is read after it is not what the state had when it was opened. -/
theorem open_needed : ∃ (o : Op) (w w' : World),
    Quiet small o ∧ Step plain w w' o ∧ small.eval plain w = 1 ∧ w' 0 ≠ w 0 :=
  ⟨.call ⟨onto 0, small⟩, fun _ => 7, fun s => if s = 0 then 3 else 7,
    fun _ => .two (.buffer rfl) .lit,
    ⟨fun s h => ite_eq_right (by intro e; exact h 0 (by rw [e]; rfl)), fun _ => 3,
      fun i s h => by rw [onto_only h]; rfl, by decide⟩,
    by decide, by decide⟩

end Pia.Lasting
