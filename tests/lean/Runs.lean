/-
The facts of a goal about two runs (tools/pia-check/Runs.pia, ADR 0122).

A `tells` clause claims that where two runs are told the same, what a call tells
is the same (ADR 0104). The goal of it has the facts of the function twice. The
second time a constant `const pia_3` that the runs may differ in is `again const
pia_3`, and one that they share, `shared`, is itself.

`Copied` is the checker's comparison of a fact with its copy: the same operators
over the same literals, down to a constant that is shared or has become its own
`again`. `repeated_sound` is the rule: a copy of what each run says holds of the
second of any two runs that share those constants. `alone_sound` is why the
other goals of the function, which speak of one run, may have these facts too:
they hold of a run and itself, whatever is shared. `told_sound` is the same for
the fact that both runs are told what a clause names, which only the goal about
two runs assumes of others.

`name_needed` and `share_needed` are what the rule does not do without: that a
constant becomes its own `again` and no other's, and that one which stays as it
is has one value in both runs. The checker proves the first. The second it takes
on piac's word.
-/
namespace Pia.Runs

abbrev Run := Nat → Nat

/-- A constant of the first run, or the second run's own. -/
inductive Name
  | first (n : Nat)
  | again (n : Nat)

inductive Term
  | lit (n : Nat)
  | name (x : Name)
  | one (f : Nat) (a : Term)
  | two (f : Nat) (a b : Term)

/-- What the operators mean. -/
structure Means where
  one : Nat → Nat → Nat
  two : Nat → Nat → Nat → Nat

/-- What a constant is when the runs are `a` and `b`. -/
def pair (a b : Run) : Name → Nat
  | .first n => a n
  | .again n => b n

def Term.eval (m : Means) (v : Name → Nat) : Term → Nat
  | .lit n => n
  | .name x => v x
  | .one f a => m.one f (a.eval m v)
  | .two f a b => m.two f (a.eval m v) (b.eval m v)

/-- The term `q` says of the second run what `p` does of the first. -/
inductive Copied (shared : Nat → Prop) : Term → Term → Prop
  | lit {n} : Copied shared (.lit n) (.lit n)
  | same {n} : shared n → Copied shared (.name (.first n)) (.name (.first n))
  | other {n} : Copied shared (.name (.first n)) (.name (.again n))
  | one {f p q} : Copied shared p q → Copied shared (.one f p) (.one f q)
  | two {f p q r s} : Copied shared p q → Copied shared r s →
      Copied shared (.two f p r) (.two f q s)

theorem copied_eval {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a b c : Run) (agree : ∀ n, shared n → a n = b n) :
    q.eval m (pair a b) = p.eval m (pair b c) := by
  induction h with
  | lit => rfl
  | same hs => exact agree _ hs
  | other => rfl
  | one _ ih => simp only [Term.eval, ih]
  | two _ _ ih ih' => simp only [Term.eval, ih, ih']

/-- A fact that holds in each run holds of the second of two, as its copy. -/
theorem repeated_sound {shared} (m : Means) (Runs : Run → Prop) {p q : Term}
    (h : Copied shared p q) (each : ∀ a c, Runs a → p.eval m (pair a c) ≠ 0)
    (a b : Run) (hb : Runs b) (agree : ∀ n, shared n → a n = b n) :
    q.eval m (pair a b) ≠ 0 := by
  rw [copied_eval m h a b b agree]
  exact each b b hb

/-- In a goal about one run, a copy says what the fact does. -/
theorem alone_sound {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a : Run) (hp : p.eval m (pair a a) ≠ 0) : q.eval m (pair a a) ≠ 0 := by
  rw [copied_eval m h a a a (fun _ _ => rfl)]
  exact hp

/-- And there both runs are told the same. -/
theorem told_sound {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a : Run) : p.eval m (pair a a) = q.eval m (pair a a) :=
  (copied_eval m h a a a (fun _ _ => rfl)).symm

/-- `again` of another constant will not do: here constant 0 is never 0 in a
run, and constant 1 is. -/
theorem name_needed : ∃ (Runs : Run → Prop) (a b : Run), Runs a ∧ Runs b ∧
    (∀ r c, Runs r → (Term.name (.first 0)).eval ⟨fun _ x => x, fun _ x _ => x⟩ (pair r c) ≠ 0) ∧
    (Term.name (.again 1)).eval ⟨fun _ x => x, fun _ x _ => x⟩ (pair a b) = 0 :=
  ⟨fun r => r 0 = 1 ∧ r 1 = 0, fun n => 1 - n, fun n => 1 - n, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    fun r _ hr => by simp [Term.eval, pair, hr.1], rfl⟩

/-- Nor will a constant that the runs do not share and that stays as it is: in
each run constants 0 and 1 are equal, and across two runs they are not. -/
theorem share_needed : ∃ (m : Means) (Runs : Run → Prop) (a b : Run), Runs a ∧ Runs b ∧
    (∀ r c, Runs r →
      (Term.two 0 (.name (.first 0)) (.name (.first 1))).eval m (pair r c) ≠ 0) ∧
    (Term.two 0 (.name (.first 0)) (.name (.again 1))).eval m (pair a b) = 0 :=
  ⟨⟨fun _ x => x, fun _ x y => if x = y then 1 else 0⟩, fun r => r 0 = r 1,
    fun _ => 0, fun _ => 1, rfl, rfl,
    fun r _ hr => by simp [Term.eval, pair, hr], rfl⟩

end Pia.Runs
