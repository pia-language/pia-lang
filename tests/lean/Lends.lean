/-
That a call lends the bytes that the function asks for (tools/pia-check/Lends.pia,
ADR 0148).

A function that says `requires unsafe lent at n` uses the n bytes from `at` on. A
caller has a slice for them just before the call, whose bounds are a goal. The
rules compare how the code makes the numbers. `Code` says of each value which
operation made it, and `Exact` is what is so of a run: what an operation gives is
what it stands for. The caller's goals say that of its sums and products, for
which the rules want `overflow=0`, and a clause has it by its meaning.

`lent_right` is that the slice then is the n bytes from the call's operand on.
`exact_needed` and `bytes_needed` are two conditions that it does not do without:
that a sum of the caller does not wrap, and that the elements of the buffer are
bytes.

The call may write those bytes. `forgotten_right` is that forgetting them, or the
wider elements that `wide_right` says have them, right after it leaves nothing
known that the call may have changed. `forget_needed` is what is wrong without,
and `up_needed` why the last element is found by rounding up.
-/
namespace Pia.Lends

/-- What made a value: a constant, or how many bytes a type takes, which no run
changes, another width of a value, a sum, a product, where a buffer starts, or a
view at an address. -/
inductive Op
  | steady (c : Nat)
  | keeps (v : Nat)
  | sum (v w : Nat)
  | times (v w : Nat)
  | address (b : Nat)
  | view (a : Nat)

abbrev Code := Nat → Option Op

/-- A run: the number that a value is, or where the buffer that it is starts. -/
structure Run where
  num : Nat → Nat
  at_ : Nat → Nat

/-- `fixed` is what the constants are, the same in every function. -/
def Exact (fixed : Nat → Nat) (k : Code) (r : Run) : Prop :=
  ∀ v op, k v = some op → match op with
    | .steady c => r.num v = fixed c
    | .keeps w => r.num v = r.num w
    | .sum a b => r.num v = r.num a + r.num b
    | .times a b => r.num v = r.num a * r.num b
    | .address b => r.num v = r.at_ b
    | .view a => r.at_ v = r.num a

/-- `bare`: b is v, or what v is another width of. -/
inductive Bare (k : Code) : Nat → Nat → Prop
  | same {v} : Bare k v v
  | keeps {v w b} : k v = some (.keeps w) → Bare k w b → Bare k v b

/-- `one`. -/
inductive One (k : Code) (v w : Nat) : Prop
  | same {a} : Bare k v a → Bare k w a → One k v w
  | steady {a b c} : Bare k v a → Bare k w b → k a = some (.steady c) → k b = some (.steady c) → One k v w
  | address {a b x} : Bare k v a → Bare k w b → k a = some (.address x) → k b = some (.address x) → One k v w

/-- `alike`: w is made of the operands `arg` as v is of the first `takes` values
of the function called. -/
inductive Alike (q k : Code) (takes : Nat) (arg : Nat → Nat) : Nat → Nat → Prop
  | passed {v w a b} : Bare q v a → Bare k w b → a < takes → One k (arg a) b → Alike q k takes arg v w
  | steady {v w a b c} : Bare q v a → Bare k w b → q a = some (.steady c) → k b = some (.steady c) →
      Alike q k takes arg v w
  | sum {v w a b v1 v2 w1 w2} : Bare q v a → Bare k w b → q a = some (.sum v1 v2) → k b = some (.sum w1 w2) →
      Alike q k takes arg v1 w1 → Alike q k takes arg v2 w2 → Alike q k takes arg v w
  | times {v w a b v1 v2 w1 w2} : Bare q v a → Bare k w b → q a = some (.times v1 v2) → k b = some (.times w1 w2) →
      Alike q k takes arg v1 w1 → Alike q k takes arg v2 w2 → Alike q k takes arg v w

/-- `at_start`. -/
inductive AtStart (k : Code) (b a : Nat) : Prop
  | address {x} : Bare k a x → k x = some (.address b) → AtStart k b a
  | view {y} : k b = some (.view y) → One k y a → AtStart k b a

/-- `begins`: a is where the byte lo of the buffer b is. `none` is the constant 0. -/
inductive Begins (k : Code) (none : Nat) (b : Nat) : Nat → Nat → Prop
  | start {a lo x} : Bare k lo x → k x = some (.steady none) → AtStart k b a → Begins k none b a lo
  | right {a lo x y a1 a2 l1 l2} : Bare k a x → Bare k lo y → k x = some (.sum a1 a2) → k y = some (.sum l1 l2) →
      One k a2 l2 → Begins k none b a1 l1 → Begins k none b a lo
  | left {a lo x y a1 a2 l1 l2} : Bare k a x → Bare k lo y → k x = some (.sum a1 a2) → k y = some (.sum l1 l2) →
      One k a1 l2 → Begins k none b a2 l1 → Begins k none b a lo

variable {fixed : Nat → Nat} {k q : Code} {r s : Run}

theorem bare_right {v b : Nat} (e : Exact fixed k r) (h : Bare k v b) : r.num v = r.num b := by
  induction h with
  | same => rfl
  | keeps h _ ih => exact (e _ _ h).trans ih

theorem one_right {v w : Nat} (e : Exact fixed k r) (h : One k v w) : r.num v = r.num w := by
  cases h with
  | same h g => rw [bare_right e h, bare_right e g]
  | steady h g i j => rw [bare_right e h, bare_right e g, e _ _ i, e _ _ j]
  | address h g i j => rw [bare_right e h, bare_right e g, e _ _ i, e _ _ j]

theorem alike_right {takes : Nat} {arg : Nat → Nat} {v w : Nat} (e : Exact fixed k r) (f : Exact fixed q s)
    (given : ∀ i, i < takes → s.num i = r.num (arg i)) (h : Alike q k takes arg v w) : s.num v = r.num w := by
  induction h with
  | passed h g i j => rw [bare_right f h, bare_right e g, given _ i, one_right e j]
  | steady h g i j => rw [bare_right f h, bare_right e g, f _ _ i, e _ _ j]
  | sum h g i j _ _ m n => rw [bare_right f h, bare_right e g, f _ _ i, e _ _ j, m, n]
  | times h g i j _ _ m n => rw [bare_right f h, bare_right e g, f _ _ i, e _ _ j, m, n]

theorem begins_right {none b a lo : Nat} (e : Exact fixed k r) (hz : fixed none = 0) (h : Begins k none b a lo) :
    r.num a = r.at_ b + r.num lo := by
  induction h with
  | start h g i =>
    rw [bare_right e h, e _ _ g, hz, Nat.add_zero]
    cases i with
    | address i j => rw [bare_right e i, e _ _ j]
    | view i j => rw [← one_right e j]; exact (e _ _ i).symm
  | right h g i j l _ ih =>
    have h1 := e _ _ i
    have h2 := e _ _ j
    have h3 := one_right e l
    simp only at h1 h2
    rw [bare_right e h, bare_right e g]
    omega
  | left h g i j l _ ih =>
    have h1 := e _ _ i
    have h2 := e _ _ j
    have h3 := one_right e l
    simp only at h1 h2
    rw [bare_right e h, bare_right e g]
    omega

/-- The addresses that elements lo to hi of a buffer take, each of `size` bytes. -/
def Takes (start size lo hi x : Nat) : Prop := start + lo * size ≤ x ∧ x < start + hi * size

/-- `lent`: the slice from lo to hi of the bytes b is the n bytes at `at_` that
the function asks for, the parameter that `at_` is and the number that n is. -/
theorem lent_right {none takes : Nat} {arg : Nat → Nat} {b lo hi h base long at_ a n : Nat}
    (e : Exact fixed k r) (f : Exact fixed q s) (hz : fixed none = 0)
    (given : ∀ i, i < takes → s.num i = r.num (arg i))
    (ha : Bare q at_ a) (hb : a < takes) (starts : Begins k none b (arg a) lo)
    (hh : Bare k hi h) (hs : k h = some (.sum base long)) (hl : One k base lo)
    (hn : Alike q k takes arg n long) (x : Nat) :
    Takes (r.at_ b) 1 (r.num lo) (r.num hi) x ↔ s.num at_ ≤ x ∧ x < s.num at_ + s.num n := by
  have h1 := begins_right e hz starts
  have h2 := e _ _ hs
  have h3 := one_right e hl
  have h4 := alike_right e f given hn
  have h5 := bare_right f ha
  have h6 := bare_right e hh
  have h7 := given a hb
  simp only at h2
  unfold Takes
  omega

/-- In eight bits a slice's end that wraps, 250 + 10, is before its start, so
the ten bytes from 250 on are not lent. -/
theorem exact_needed : ∃ lo n : Nat, ¬ ∀ x, Takes 0 1 lo ((lo + n) % 2 ^ 8) x ↔ lo ≤ x ∧ x < lo + n :=
  ⟨250, 10, fun h => by have := (h 250).2 (by omega); unfold Takes at this; omega⟩

/-- Elements 8 to 16 of a buffer of eight bytes each are not the eight bytes
from 8 on. -/
theorem bytes_needed : ¬ ∀ x, Takes 0 8 8 16 x ↔ 8 ≤ x ∧ x < 16 :=
  fun h => by have := (h 8).2 (by omega); unfold Takes at this; omega

/-- `wide`: the elements of z bytes each from lo / z to (hi + (z - 1)) / z have
every byte from lo to hi. -/
theorem wide_right {z : Nat} (hz : 0 < z) (start lo hi x : Nat) (h : Takes start 1 lo hi x) :
    Takes start z (lo / z) ((hi + (z - 1)) / z) x := by
  unfold Takes at *
  have h1 : lo / z * z ≤ lo := Nat.div_mul_le_self lo z
  have h2 := Nat.div_add_mod (hi + (z - 1)) z
  have h3 := Nat.mod_lt (hi + (z - 1)) hz
  rw [Nat.mul_comm] at h2
  omega

/-- `forgets`: `known` is what is taken to be so of the memory before the call,
of each address, and the call writes only what it was lent. What is still taken
to be so after the bytes in `gone` are forgotten is so of the memory then. -/
theorem forgotten_right {before after : Nat → Nat} {known : Nat → Nat → Prop} {lent gone : Nat → Prop}
    (had : ∀ x, known x (before x)) (writes : ∀ x, ¬ lent x → after x = before x)
    (all : ∀ x, lent x → gone x) (x : Nat) (h : ¬ gone x) : known x (after x) := by
  rw [writes x (fun l => h (all x l))]
  exact had x

/-- Without that, what was so before the call may not be after it. -/
theorem forget_needed : ∃ (before after : Nat → Nat) (known : Nat → Nat → Prop) (lent : Nat → Prop),
    (∀ x, known x (before x)) ∧ (∀ x, ¬ lent x → after x = before x) ∧ ¬ known 0 (after 0) :=
  ⟨fun _ => 0, fun _ => 1, fun _ v => v = 0, fun _ => True, fun _ => rfl, fun _ h => absurd trivial h, by decide⟩

/-- The bytes 0 to 12 are in two elements of eight bytes, not in 12 / 8. -/
theorem up_needed : ¬ ∀ x, Takes 0 1 0 12 x → Takes 0 8 0 (12 / 8) x :=
  fun h => by have := h 9 (by unfold Takes; omega); unfold Takes at this; omega

end Pia.Lends
