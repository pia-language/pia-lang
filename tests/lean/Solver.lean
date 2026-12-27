/-
What pia-check's own solver takes the terms of a goal to mean (ADR 0122).
tools/pia-check/Solver.pia proves that no world makes a refuted goal's facts and
what it asks, which is the claim denied, all true. A world there is any values
for the rows of the table of terms that are `Fair` and `Exact`, each row by its
operator, and `Steady`, each two rows together. This file proves:

1. `sem_world`: what SMT means by the terms is a world, whatever it takes the
   constants, the functions and the operators that the solver does not know for.
2. `refuted_sound`: so a refuted goal's claim follows from its facts.
3. `sort_needed`: two rows with one operator, the same arguments and different
   sorts may differ, as an array with one value everywhere does.
4. `fits_needed`: a sum that does not fit is not the sum of its arguments' sizes.

What it takes as given: that a row's name is its operator with its attributes,
that a number is the one its digits spell (tests/lean/Literals.lean) as the bits of
its sort read with a sign, and that the sorts of class 49 are 68 and 132 bits wide.
-/
namespace Pia.Solver

/-- A value of any sort. The others are named by a number: arrays, functions,
real numbers and values of the sorts of theories. -/
inductive V where
  | bool (b : Bool)
  | num (n : Int)
  | other (sort : Nat) (n : Nat)

/-- An operator, by what the solver's classes tell of it. `known` ones give the
same of the same arguments and sort. `unknown` ones, such as a quantifier, whose
value is not one of its arguments' values, need not. -/
inductive Op where
  | tru | fls | not | and | or | implies | eq | ite
  | le | lt | gt | ge
  | add | neg | mul
  | lit (n : Int)
  | known (name : Nat)
  | unknown (name : Nat)

structure Row where
  op : Op
  /-- 0 is the sort of truth values. -/
  sort : Nat
  args : List Nat

def yes : V → Bool
  | .bool b => b
  | _ => false

def size : V → Int
  | .num n => n
  | _ => 0

/-- Rows p and q have arguments that stand for the same, one for one. -/
def Twins (at' : Nat → V) (p q : Row) : Prop := p.args.map at' = q.args.map at'

/-- What 68 bits hold, read with a sign. -/
def Fits (n : Int) : Prop := -2 ^ 67 ≤ n ∧ n < 2 ^ 67

/-- A sort of at least 68 bits: `width` is 0 for one that is not bits. -/
def Wide (width : Nat → Nat) (sort : Nat) : Prop := 68 ≤ width sort

def Exact (width : Nat → Nat) (at' : Nat → V) (t : Nat) (r : Row) : Prop :=
  match r.op, r.args with
  | .lit n, _ => size (at' t) = n
  | .add, [a, b] => Wide width r.sort → Fits (size (at' a) + size (at' b)) → size (at' t) = size (at' a) + size (at' b)
  | .neg, [a] => Wide width r.sort → Fits (0 - size (at' a)) → size (at' t) = 0 - size (at' a)
  | .mul, [a, b] => Wide width r.sort → Fits (size (at' a) * size (at' b)) → size (at' t) = size (at' a) * size (at' b)
  | _, _ => True

def Fair (at' : Nat → V) (t : Nat) (r : Row) : Prop :=
  match r.op, r.args with
  | .tru, _ => yes (at' t) = true
  | .fls, _ => yes (at' t) = false
  | .not, [a] => yes (at' t) = !yes (at' a)
  | .and, [a, b] => yes (at' t) = (yes (at' a) && yes (at' b))
  | .or, [a, b] => yes (at' t) = (yes (at' a) || yes (at' b))
  | .implies, [a, b] => yes (at' t) = (!yes (at' a) || yes (at' b))
  | .eq, [a, b] => (yes (at' t) = true ↔ at' a = at' b)
  | .le, [a, b] => (yes (at' t) = true ↔ size (at' a) ≤ size (at' b))
  | .lt, [a, b] => (yes (at' t) = true ↔ size (at' a) < size (at' b))
  | .gt, [a, b] => (yes (at' t) = true ↔ size (at' a) > size (at' b))
  | .ge, [a, b] => (yes (at' t) = true ↔ size (at' a) ≥ size (at' b))
  | .ite, [a, b, c] => at' t = if yes (at' a) then at' b else at' c
  | _, _ => True

def Op.Known : Op → Prop
  | .unknown _ => False
  | _ => True

structure Steady (width : Nat → Nat) (at' : Nat → V) (p q : Nat) (r s : Row) : Prop where
  same : r.op.Known → r.op = s.op → r.sort = s.sort → Twins at' r s → at' p = at' q
  bools : r.sort = 0 → s.sort = 0 → yes (at' p) = yes (at' q) → at' p = at' q
  numbers : Wide width r.sort → r.sort = s.sort → size (at' p) = size (at' q) → at' p = at' q

structure World (width : Nat → Nat) (rows : Nat → Option Row) (at' : Nat → V) : Prop where
  fair : ∀ t r, rows t = some r → Fair at' t r
  exact : ∀ t r, rows t = some r → Exact width at' t r
  steady : ∀ p q r s, rows p = some r → rows q = some s → Steady width at' p q r s

/-- What SMT gives an operator of values, where `f` says what it takes each
constant, function and other operator for, at each sort. Arithmetic is on the bits
of the sort, read with a sign. -/
noncomputable def sem (width : Nat → Nat) (f : Nat → Nat → List V → V) (op : Op) (sort : Nat) (vs : List V) : V :=
  open Classical in
  match op, vs with
  | .tru, _ => .bool true
  | .fls, _ => .bool false
  | .not, [a] => .bool (!yes a)
  | .and, [a, b] => .bool (yes a && yes b)
  | .or, [a, b] => .bool (yes a || yes b)
  | .implies, [a, b] => .bool (!yes a || yes b)
  | .eq, [a, b] => .bool (decide (a = b))
  | .le, [a, b] => .bool (decide (size a ≤ size b))
  | .lt, [a, b] => .bool (decide (size a < size b))
  | .gt, [a, b] => .bool (decide (size a > size b))
  | .ge, [a, b] => .bool (decide (size a ≥ size b))
  | .ite, [a, b, c] => if yes a then b else c
  | .add, [a, b] => .num ((size a + size b).bmod (2 ^ width sort))
  | .neg, [a] => .num ((0 - size a).bmod (2 ^ width sort))
  | .mul, [a, b] => .num ((size a * size b).bmod (2 ^ width sort))
  | .lit n, _ => .num n
  | .known k, vs => f k sort vs
  | _, vs => f 0 sort vs

/-- The values `at'` are what SMT means by the rows: each is its operator's, or
anything of its sort where the solver does not know the operator. -/
structure Meant (width : Nat → Nat) (f : Nat → Nat → List V → V) (rows : Nat → Option Row) (at' : Nat → V) : Prop where
  made : ∀ t r, rows t = some r → r.op.Known → at' t = sem width f r.op r.sort (r.args.map at')
  sorted : ∀ t r, rows t = some r → r.sort = 0 → ∃ b, at' t = .bool b
  bits : ∀ t r, rows t = some r → Wide width r.sort → ∃ n, at' t = .num n

theorem bmod_fits {n : Int} {w : Nat} (hw : 68 ≤ w) (h : Fits n) : n.bmod (2 ^ w) = n := by
  have hp : (2 : Int) ^ 68 ≤ 2 ^ w := by exact_mod_cast Nat.pow_le_pow_right (by decide) hw
  obtain ⟨h1, h2⟩ := h
  apply Int.bmod_eq_of_le <;> push_cast <;> omega

theorem sem_exact {width f rows at'} (h : Meant width f rows at') {t r} (hr : rows t = some r) :
    Exact width at' t r := by
  have m := h.made t r hr
  obtain ⟨op, sort, args⟩ := r
  unfold Exact
  split <;> simp_all [Op.Known, sem, size]
  all_goals exact fun hw hf => bmod_fits hw (by simpa using hf)

theorem sem_fair {width f rows at'} (h : Meant width f rows at') {t r} (hr : rows t = some r) : Fair at' t r := by
  have m := h.made t r hr
  obtain ⟨op, sort, args⟩ := r
  unfold Fair
  split <;> simp_all [Op.Known, sem, yes]

theorem sem_steady {width f rows at'} (h : Meant width f rows at') {p q r s} (hr : rows p = some r)
    (hs : rows q = some s) : Steady width at' p q r s where
  same hk ho hsort ht := by
    rw [h.made p r hr hk, h.made q s hs (ho ▸ hk), ho, hsort, ht]
  bools h0 h1 hy := by
    obtain ⟨a, ha⟩ := h.sorted p r hr h0
    obtain ⟨b, hb⟩ := h.sorted q s hs h1
    rw [ha, hb] at hy ⊢
    simpa [yes] using hy
  numbers hw hsort hy := by
    obtain ⟨a, ha⟩ := h.bits p r hr hw
    obtain ⟨b, hb⟩ := h.bits q s hs (hsort ▸ hw)
    rw [ha, hb] at hy ⊢
    simpa [size] using hy

theorem sem_world {width f rows at'} (h : Meant width f rows at') : World width rows at' :=
  ⟨fun _ _ hr => sem_fair h hr, fun _ _ hr => sem_exact h hr, fun _ _ _ _ hr hs => sem_steady h hr hs⟩

/-- No world has the facts and the row that a goal asks all true. -/
def Refuted (width : Nat → Nat) (rows : Nat → Option Row) (facts : List Nat) (ask : Nat) : Prop :=
  ∀ at', World width rows at' → ¬((∀ x ∈ facts, yes (at' x) = true) ∧ yes (at' ask) = true)

/-- What a goal asks is its claim denied, so a refuted goal's claim is true
wherever its facts are. -/
theorem refuted_sound {width f rows at' facts ask} {claim : Prop} (h : Refuted width rows facts ask)
    (m : Meant width f rows at') (denied : ¬claim → yes (at' ask) = true)
    (hf : ∀ x ∈ facts, yes (at' x) = true) : claim :=
  Classical.byContradiction fun hc => h at' (sem_world m) ⟨hf, denied hc⟩

/-- Without its condition on sorts, `same` would be false of what SMT means. -/
theorem sort_needed (width : Nat → Nat) : ∃ (f : Nat → Nat → List V → V) (op : Op) (vs : List V),
    op.Known ∧ sem width f op 1 vs ≠ sem width f op 2 vs :=
  ⟨fun _ s _ => .other s 0, .known 0, [], trivial, by simp [sem]⟩

/-- Without `Fits`, `Exact` would be false of what SMT means: the greatest
number of 68 bits and 1 make the least. -/
theorem fits_needed (f : Nat → Nat → List V → V) :
    size (sem (fun _ => 68) f .add 1 [.num (2 ^ 67 - 1), .num 1]) ≠ 2 ^ 67 := by
  simp only [sem, size]
  decide

end Pia.Solver
