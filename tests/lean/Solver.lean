/-
What pia-check's own solver takes the terms of a goal to mean (ADR 0122).
tools/pia-check/Solver.pia proves that no world makes a refuted goal's facts and
what it asks, which is the claim denied, all true. A world there is any values
for the rows of the table of terms that are `Fair` and `Exact`, each row by its
operator, and `Steady`, each two rows together, and where a row that says that
a number is what its division gives back is true. This file proves:

1. `sem_world`: what SMT means by the terms is a world, whatever it takes the
   constants, the functions and the operators that the solver does not know for.
2. `refuted_sound`: so a refuted goal's claim follows from its facts, and
   `follows_sound`: a fact that is refuted false follows from those before it.
3. `sort_needed`: two rows with one operator, the same arguments and different
   sorts may differ, as an array with one value everywhere does.
4. `fits_needed`: a sum that does not fit is not the sum of its arguments' sizes.
5. `work_tells`: what the solver takes the operators on bits and the divisions to
   say of the number they make holds of the bits that SMT makes.
   `bits_split`: a / b * b + a % b is a in any number of bits, for b = 0 too.
6. `grown_meant`: when Pia.Check.Instances adds rows, for instances of the
   function's quantifiers, for new constants and for what arrays are, and
   Pia.Check.Grown finds them `Grown`, there are values for the new rows that SMT
   means by them, whatever it takes the function's own for, and each row that is
   given is true of these.
7. `grown_sound`: so a goal refuted over those rows has a claim that follows
   from its facts, by the function's own terms alone.

What it takes as given: that a row's name is its operator with its attributes,
that a number is the one its digits spell (tests/lean/Literals.lean) as the bits of
its sort read with a sign, that the sorts of class 49 are 68 bits wide and those
of class 66 are 132, that the function's own rows are well sorted, and that a
variable of a quantifier is one row, which no other row stands for.
-/
namespace Pia.Solver

/-- A value of any sort. The others are named by numbers: arrays, functions,
real numbers and values of the sorts of theories. -/
inductive V where
  | bool (b : Bool)
  | num (n : Int)
  | other (sort : Nat) (n : Nat → Nat)

/-- The operators on bits and the divisions. -/
inductive Work where
  | and | or | xor | ashr | shl | sdiv | srem | smod

/-- An operator, by what the solver's classes tell of it. `known` ones give the
same of the same arguments and sort. `unknown` ones, such as a quantifier, whose
value is not one of its arguments' values, need not. -/
inductive Op where
  | tru | fls | not | and | or | implies | eq | ite
  | le | lt | gt | ge
  | add | neg | mul
  | work (k : Work)
  | lit (n : Int)
  | known (name : Nat)
  | unknown (name : Nat)
  /-- The variable of a quantifier. -/
  | bound
  /-- A quantifier of so many variables, which its row has before its body. -/
  | all (vars : Nat)
  | any (vars : Nat)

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

/-- What SMT gives them. -/
def Work.bits {w : Nat} : Work → BitVec w → BitVec w → BitVec w
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .ashr, a, b => a.sshiftRight' b
  | .shl, a, b => a <<< b
  | .sdiv, a, b => a.smtSDiv b
  | .srem, a, b => a.srem b
  | .smod, a, b => a.smod b

/-- 2 to the b, and 1 for a b below 0. -/
def power (b : Int) : Int := 2 ^ b.toNat

/-- Where a and b are less than a power of 2, so is t. -/
def Roofed (a b t : Int) : Prop := ∀ m : Nat, a < 2 ^ m → b < 2 ^ m → t < 2 ^ m

/-- t is what is left of a when b is taken away as often as it goes into it:
`rests` of World.pia, whose `quot` is this division for a b above 0. -/
def Rest (a b t : Int) : Prop := t = a - b * (a / b)

/-- Where b is a mask, one less than a power of 2, t is what that leaves of a. -/
def Masked (a b t : Int) : Prop := ∀ m : Nat, b + 1 = 2 ^ m → Rest a (b + 1) t

/-- What the solver takes such an operator to say of the t that it makes of a
and b: `tells` of tools/pia-check/World.pia. -/
def Tells : Work → Int → Int → Int → Prop
  | .and, a, b, t => (0 ≤ a → 0 ≤ t ∧ t ≤ a) ∧ (0 ≤ b → 0 ≤ t ∧ t ≤ b) ∧ Masked a b t ∧ Masked b a t
  | .or, a, b, t => 0 ≤ a → 0 ≤ b → a ≤ t ∧ b ≤ t ∧ Roofed a b t
  | .xor, a, b, t => 0 ≤ a → 0 ≤ b → 0 ≤ t ∧ Roofed a b t
  | .ashr, a, b, t => 0 ≤ b →
      (0 ≤ a → 0 ≤ t ∧ t ≤ a) ∧ (a ≤ 0 → a ≤ t ∧ t ≤ 0) ∧ power b * t ≤ a ∧ a < power b * t + power b
  | .shl, a, b, t => 0 ≤ b → Fits (a * power b) → t = a * power b
  | .sdiv, a, b, t => 0 < b →
      (0 ≤ a → 0 ≤ t ∧ t ≤ a ∧ b * t ≤ a ∧ a < b * t + b) ∧ (a ≤ 0 → a ≤ t ∧ t ≤ 0 ∧ a ≤ b * t ∧ b * t < a + b)
  | .srem, a, b, t => 0 < b →
      (0 ≤ a → 0 ≤ t ∧ t ≤ a ∧ t < b) ∧ (a ≤ 0 → a ≤ t ∧ t ≤ 0 ∧ 0 - b < t) ∧ (0 ≤ a → a < b → t = a) ∧ (0 ≤ a → Rest a b t)
  | .smod, a, b, t => 0 < b → 0 ≤ t ∧ t < b ∧ (0 ≤ a → t ≤ a) ∧
      (0 ≤ a → a < b → t = a) ∧ (b ≤ a → a < b + b → t = a - b) ∧ (a < 0 → 0 ≤ a + b → t = a + b) ∧ Rest a b t

/-- A sort of at least 68 bits: `width` is 0 for one that is not bits. -/
def Wide (width : Nat → Nat) (sort : Nat) : Prop := 68 ≤ width sort

/-- A number that a sort of so many bits has: `roomy` of World.pia, which says
less than 132 bits could. -/
def Roomy (w : Nat) (n : Int) : Prop := if 132 ≤ w then -2 ^ 100 ≤ n ∧ n < 2 ^ 100 else Fits n

def Exact (width : Nat → Nat) (at' : Nat → V) (t : Nat) (r : Row) : Prop :=
  match r.op, r.args with
  | .lit n, _ => size (at' t) = n
  | .add, [a, b] => Wide width r.sort → Roomy (width r.sort) (size (at' a) + size (at' b)) → size (at' t) = size (at' a) + size (at' b)
  | .neg, [a] => Wide width r.sort → Roomy (width r.sort) (0 - size (at' a)) → size (at' t) = 0 - size (at' a)
  | .mul, [a, b] => Wide width r.sort → Roomy (width r.sort) (size (at' a) * size (at' b)) → size (at' t) = size (at' a) * size (at' b)
  | .work k, [a, b] =>
    Wide width r.sort → Fits (size (at' a)) → Fits (size (at' b)) → Tells k (size (at' a)) (size (at' b)) (size (at' t))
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
  | .unknown _ | .bound | .all _ | .any _ => False
  | _ => True

structure Steady (width : Nat → Nat) (at' : Nat → V) (p q : Nat) (r s : Row) : Prop where
  same : r.op.Known → r.op = s.op → r.sort = s.sort → Twins at' r s → at' p = at' q
  bools : r.sort = 0 → s.sort = 0 → yes (at' p) = yes (at' q) → at' p = at' q
  numbers : Wide width r.sort → r.sort = s.sort → size (at' p) = size (at' q) → at' p = at' q
  /-- A sum and a product are the same turned round. -/
  turned : r.op = .add ∨ r.op = .mul → r.op = s.op → r.sort = s.sort → ∀ a b c d, r.args = [a, b] → s.args = [c, d] →
    at' a = at' d → at' b = at' c → at' p = at' q

/-- Row t says that a / b * b + a % b is a, all of one sort of numbers. -/
structure Divides (width : Nat → Nat) (rows : Nat → Option Row) (t a b : Nat) (z : Nat) : Prop where
  wide : Wide width z
  number : ∃ r, rows a = some r ∧ r.sort = z
  parts : ∃ s m q r, (∃ y, rows t = some ⟨.eq, y, [s, a]⟩) ∧ rows s = some ⟨.add, z, [m, r]⟩ ∧ rows m = some ⟨.mul, z, [q, b]⟩ ∧
    rows q = some ⟨.work .sdiv, z, [a, b]⟩ ∧ rows r = some ⟨.work .srem, z, [a, b]⟩

structure World (width : Nat → Nat) (rows : Nat → Option Row) (at' : Nat → V) : Prop where
  fair : ∀ t r, rows t = some r → Fair at' t r
  exact : ∀ t r, rows t = some r → Exact width at' t r
  narrow : ∀ t r, rows t = some r → width r.sort = 68 → Fits (size (at' t))
  steady : ∀ p q r s, rows p = some r → rows q = some s → Steady width at' p q r s
  splits : ∀ t a b z, Divides width rows t a b z → yes (at' t) = true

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
  | .work k, [a, b] => .num (k.bits (BitVec.ofInt (width sort) (size a)) (BitVec.ofInt (width sort) (size b))).toInt
  | .lit n, _ => .num n
  | .known k, vs => f k sort vs
  | _, vs => f 0 sort vs

/-- What w bits hold, read with a sign. -/
def Held (w : Nat) (n : Int) : Prop := -2 ^ (w - 1) ≤ n ∧ n < 2 ^ (w - 1)

/-- The values `at'` are what SMT means by the rows: each is its operator's, or
anything of its sort where the solver does not know the operator. -/
structure Meant (width : Nat → Nat) (f : Nat → Nat → List V → V) (rows : Nat → Option Row) (at' : Nat → V) : Prop where
  made : ∀ t r, rows t = some r → r.op.Known → at' t = sem width f r.op r.sort (r.args.map at')
  sorted : ∀ t r, rows t = some r → r.sort = 0 → ∃ b, at' t = .bool b
  bits : ∀ t r, rows t = some r → Wide width r.sort → ∃ n, at' t = .num n ∧ Held (width r.sort) n

theorem bmod_fits {n : Int} {w : Nat} (hw : 68 ≤ w) (h : Fits n) : n.bmod (2 ^ w) = n := by
  have hp : (2 : Int) ^ 68 ≤ 2 ^ w := by exact_mod_cast Nat.pow_le_pow_right (by decide) hw
  obtain ⟨h1, h2⟩ := h
  apply Int.bmod_eq_of_le <;> push_cast <;> omega

theorem bmod_roomy {n : Int} {w : Nat} (hw : 68 ≤ w) (h : Roomy w n) : n.bmod (2 ^ w) = n := by
  unfold Roomy at h
  split at h
  · have hp : (2 : Int) ^ 132 ≤ 2 ^ w := by exact_mod_cast Nat.pow_le_pow_right (by decide) ‹132 ≤ w›
    obtain ⟨h1, h2⟩ := h
    apply Int.bmod_eq_of_le <;> push_cast <;> omega
  · exact bmod_fits hw h

theorem toInt_fits {n : Int} {w : Nat} (hw : 68 ≤ w) (h : Fits n) : (BitVec.ofInt w n).toInt = n := by
  rw [BitVec.toInt_ofInt, bmod_fits hw h]

/-- Bits that say a number that is not below 0 say it without a sign too. -/
theorem toNat_fits {n : Int} {w : Nat} (hw : 68 ≤ w) (h : Fits n) (h0 : 0 ≤ n) :
    (BitVec.ofInt w n).toNat = n.toNat ∧ n.toNat < 2 ^ 67 := by
  have hp : (2 : Int) ^ 68 ≤ 2 ^ w := by exact_mod_cast Nat.pow_le_pow_right (by decide) hw
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by push_cast; omega)]
  · omega

theorem small_toInt {w : Nat} (hw : 68 ≤ w) (x : BitVec w) (h : x.toNat < 2 ^ 67) : x.toInt = x.toNat := by
  have hp : 2 ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  exact BitVec.toInt_eq_toNat_of_lt (by omega)

theorem below_pow {a : Int} {m : Nat} (h0 : 0 ≤ a) (h : a < 2 ^ m) : a.toNat < 2 ^ m := by
  have : ((2 ^ m : Nat) : Int) = 2 ^ m := by push_cast; rfl
  omega

theorem tdiv_tells {a b : Int} (hb : 0 < b) : 
      (0 ≤ a → 0 ≤ a.tdiv b ∧ a.tdiv b ≤ a ∧ b * a.tdiv b ≤ a ∧ a < b * a.tdiv b + b) ∧
      (a ≤ 0 → a ≤ a.tdiv b ∧ a.tdiv b ≤ 0 ∧ a ≤ b * a.tdiv b ∧ b * a.tdiv b < a + b) := by
  have pos : ∀ c : Int, 0 ≤ c → 0 ≤ c.tdiv b ∧ c.tdiv b ≤ c ∧ b * c.tdiv b ≤ c ∧ c < b * c.tdiv b + b := by
    intro c hc
    rw [Int.tdiv_eq_ediv_of_nonneg hc]
    have h1 := Int.mul_ediv_add_emod c b
    have h2 := Int.emod_nonneg c (by omega : b ≠ 0)
    have h3 := Int.emod_lt_of_pos c hb
    exact ⟨Int.ediv_nonneg hc (by omega), Int.ediv_le_self _ hc, by omega, by omega⟩
  refine ⟨pos a, fun ha => ?_⟩
  have h := pos (-a) (by omega)
  rw [Int.neg_tdiv, Int.mul_neg] at h
  omega

theorem masked_and {w : Nat} (hw : 68 ≤ w) {a b : Int} (hb : Fits b) :
    Masked a b (BitVec.ofInt w a &&& BitVec.ofInt w b).toInt := by
  intro m hm
  have pm : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  obtain ⟨n1, n2⟩ := toNat_fits hw hb (by omega)
  have cm : ((2 ^ m : Nat) : Int) = 2 ^ m := by push_cast; rfl
  have lm : m ≤ w := by
    rcases Nat.le_total m w with h | h
    · exact h
    · have h1 : 2 ^ w ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
      have h2 : 2 ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      omega
  have nb : b.toNat = 2 ^ m - 1 := by omega
  have e : (BitVec.ofInt w a &&& BitVec.ofInt w b).toNat = (BitVec.ofInt w a).toNat % 2 ^ m := by
    rw [BitVec.toNat_and, n1, nb, Nat.and_two_pow_sub_one_eq_mod]
  have lt : (BitVec.ofInt w a &&& BitVec.ofInt w b).toNat ≤ b.toNat := by
    rw [BitVec.toNat_and, ← n1]; exact Nat.and_le_right
  have c : ((BitVec.ofInt w a).toNat : Int) = a % ((2 ^ w : Nat) : Int) := by
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Nat.two_pow_pos w; omega))]
  have d : ((2 ^ m : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 lm)
  rw [small_toInt hw _ (by omega), e, hm, ← cm, Int.natCast_emod, c, Int.emod_emod_of_dvd _ d]
  have := Int.mul_ediv_add_emod a ((2 ^ m : Nat) : Int)
  unfold Rest
  omega

theorem work_tells {w : Nat} (hw : 68 ≤ w) (k : Work) {a b : Int} (ha : Fits a) (hb : Fits b) :
    Tells k a b (k.bits (BitVec.ofInt w a) (BitVec.ofInt w b)).toInt := by
  have ia := toInt_fits hw ha
  have ib := toInt_fits hw hb
  cases k <;> simp only [Tells, Work.bits]
  case and =>
    refine ⟨fun h0 => ?_, fun h0 => ?_, masked_and hw hb, by rw [BitVec.and_comm]; exact masked_and hw ha⟩
    · obtain ⟨n1, n2⟩ := toNat_fits hw ha h0
      have : (BitVec.ofInt w a &&& BitVec.ofInt w b).toNat ≤ a.toNat := by
        rw [BitVec.toNat_and, ← n1]; exact Nat.and_le_left
      rw [small_toInt hw _ (by omega)]; omega
    · obtain ⟨n1, n2⟩ := toNat_fits hw hb h0
      have : (BitVec.ofInt w a &&& BitVec.ofInt w b).toNat ≤ b.toNat := by
        rw [BitVec.toNat_and, ← n1]; exact Nat.and_le_right
      rw [small_toInt hw _ (by omega)]; omega
  case or =>
    intro h0 h1
    obtain ⟨n1, n2⟩ := toNat_fits hw ha h0
    obtain ⟨n3, n4⟩ := toNat_fits hw hb h1
    have e : (BitVec.ofInt w a ||| BitVec.ofInt w b).toNat = a.toNat ||| b.toNat := by
      rw [BitVec.toNat_or, n1, n3]
    have lt := Nat.or_lt_two_pow n2 n4
    rw [small_toInt hw _ (by omega), e]
    refine ⟨?_, ?_, fun m p q => ?_⟩
    · have := @Nat.left_le_or a.toNat b.toNat; omega
    · have := @Nat.right_le_or a.toNat b.toNat; omega
    · exact_mod_cast Nat.or_lt_two_pow (below_pow h0 p) (below_pow h1 q)
  case xor =>
    intro h0 h1
    obtain ⟨n1, n2⟩ := toNat_fits hw ha h0
    obtain ⟨n3, n4⟩ := toNat_fits hw hb h1
    have e : (BitVec.ofInt w a ^^^ BitVec.ofInt w b).toNat = a.toNat ^^^ b.toNat := by
      rw [BitVec.toNat_xor, n1, n3]
    have lt := Nat.xor_lt_two_pow n2 n4
    rw [small_toInt hw _ (by omega), e]
    refine ⟨by omega, fun m p q => ?_⟩
    exact_mod_cast Nat.xor_lt_two_pow (below_pow h0 p) (below_pow h1 q)
  case ashr =>
    intro h1
    obtain ⟨n3, n4⟩ := toNat_fits hw hb h1
    have e : ((BitVec.ofInt w a).sshiftRight' (BitVec.ofInt w b)).toInt = a / power b := by
      rw [BitVec.toInt_sshiftRight', ia, n3, Int.shiftRight_eq_div_pow, power]; push_cast; rfl
    rw [e]
    have pp : 0 < power b := Int.pow_pos (by decide)
    have q1 := Int.mul_ediv_add_emod a (power b)
    have q2 := Int.emod_nonneg a (by omega : power b ≠ 0)
    have q3 := Int.emod_lt_of_pos a pp
    refine ⟨fun h0 => ⟨Int.ediv_nonneg h0 (by omega), Int.ediv_le_self _ h0⟩, fun h0 => ⟨?_, ?_⟩, by omega, by omega⟩
    · rw [Int.le_ediv_iff_mul_le pp]
      have := Int.mul_le_mul_of_nonpos_left h0 (show (1:Int) ≤ power b by omega)
      omega
    · exact Int.ediv_nonpos_of_nonpos_of_neg h0 (by omega)
  case shl =>
    intro h1 hf
    obtain ⟨n3, n4⟩ := toNat_fits hw hb h1
    rw [BitVec.shiftLeft_eq', BitVec.toInt_shiftLeft, n3, Nat.shiftLeft_eq]
    have e : ((BitVec.ofInt w a).toNat * 2 ^ b.toNat : Nat) = ((BitVec.ofInt w a).toNat : Int) * power b := by
      simp [power]
    rw [e, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Nat.two_pow_pos w; omega)),
      Int.emod_mul_bmod, bmod_fits hw hf]
  case sdiv =>
    intro h1
    have nz : BitVec.ofInt w b ≠ 0#w := by
      intro h; rw [h] at ib; simp at ib; omega
    have t := tdiv_tells (a := a) h1
    have f : Fits (a.tdiv b) := by
      obtain ⟨p, q⟩ := ha
      rcases Int.le_total 0 a with h | h
      · have := t.1 h; constructor <;> omega
      · have := t.2 h; constructor <;> omega
    have e : (BitVec.ofInt w a).smtSDiv (BitVec.ofInt w b) = (BitVec.ofInt w a).sdiv (BitVec.ofInt w b) := by
      have ng : (BitVec.ofInt w b).neg ≠ 0#w := by
        intro h; exact nz (by simpa using congrArg BitVec.neg h)
      simp only [BitVec.smtSDiv, BitVec.sdiv, BitVec.smtUDiv_eq, nz, ng, ite_false]
      rfl
    rw [e, BitVec.toInt_sdiv, ia, ib, bmod_fits hw f]
    exact t
  case srem =>
    intro h1
    rw [BitVec.toInt_srem, ia, ib]
    have t := tdiv_tells (a := a) h1
    have m := Int.mul_tdiv_add_tmod a b
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => Int.tmod_eq_of_lt h h', fun h => ?_⟩
    rotate_right
    · rw [Int.tdiv_eq_ediv_of_nonneg h] at m
      unfold Rest
      omega
    · have h2 := t.1 h
      have := Int.mul_nonneg (Int.le_of_lt h1) h2.1
      omega
    · have h2 := t.2 h
      have := Int.mul_nonneg (Int.le_of_lt h1) (show 0 ≤ -a.tdiv b by omega)
      rw [Int.mul_neg] at this
      omega
  case smod =>
    intro h1
    rw [BitVec.toInt_smod, ia, ib, Int.fmod_eq_emod_of_nonneg _ (by omega)]
    refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h1, fun h => ?_, Int.emod_eq_of_lt,
      fun h h' => ?_, fun h h' => ?_, by have := Int.mul_ediv_add_emod a b; unfold Rest; omega⟩
    rotate_left
    · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt h' (by omega)]
    have := Int.mul_nonneg (Int.le_of_lt h1) (Int.ediv_nonneg h (Int.le_of_lt h1))
    have := Int.mul_ediv_add_emod a b
    omega
theorem sem_exact {width f rows at'} (h : Meant width f rows at') {t r} (hr : rows t = some r) :
    Exact width at' t r := by
  have m := h.made t r hr
  obtain ⟨op, sort, args⟩ := r
  unfold Exact
  split <;> simp_all [Op.Known, sem, size]
  all_goals first
    | exact fun hw ha hb => work_tells hw _ ha hb
    | exact fun hw hf => bmod_roomy hw (by simpa using hf)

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
    obtain ⟨a, ha, _⟩ := h.bits p r hr hw
    obtain ⟨b, hb, _⟩ := h.bits q s hs (hsort ▸ hw)
    rw [ha, hb] at hy ⊢
    simpa [size] using hy
  turned hk ho hsort a b c d hr' hs' h1 h2 := by
    have kr : r.op.Known := by rcases hk with e | e <;> rw [e] <;> trivial
    rw [h.made p r hr kr, h.made q s hs (ho ▸ kr), ← ho, ← hsort, hr', hs']
    rcases hk with e | e <;> simp [e, sem, h1, h2, Int.add_comm, Int.mul_comm]

theorem sem_narrow {width f rows at'} (h : Meant width f rows at') {t r} (hr : rows t = some r)
    (hw : width r.sort = 68) : Fits (size (at' t)) := by
  obtain ⟨n, hn, h1, h2⟩ := h.bits t r hr (by unfold Wide; omega)
  rw [hw] at h1 h2
  rw [hn]
  exact ⟨h1, h2⟩

/-- A number is what it is divided by times the quotient, and the remainder, in
any number of bits: of a division by 0 too, which has the number itself for its
remainder. -/
theorem bits_split {w : Nat} (x y : BitVec w) : x.smtSDiv y * y + x.srem y = x := by
  by_cases h : y = 0#w
  · subst h
    simp
  · have ng : y.neg ≠ 0#w := by
      intro h'; exact h (by simpa using congrArg BitVec.neg h')
    have e : x.smtSDiv y = x.sdiv y := by
      simp only [BitVec.smtSDiv, BitVec.sdiv, BitVec.smtUDiv_eq, h, ng, ite_false]
      rfl
    rw [e]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, BitVec.toInt_mul, BitVec.toInt_sdiv, BitVec.toInt_srem]
    rw [Int.bmod_mul_bmod, Int.bmod_add_bmod, Int.tdiv_mul_add_tmod]
    exact BitVec.toInt_bmod_cancel x

theorem sem_splits {width f rows at'} (h : Meant width f rows at') {t a b z} (d : Divides width rows t a b z) :
    yes (at' t) = true := by
  obtain ⟨hw, ⟨ra, hra, hz⟩, s, m, q, r, ⟨y, ht⟩, hs, hm, hq, hr⟩ := d
  obtain ⟨n, hn, h1, h2⟩ := h.bits a ra hra (hz ▸ hw)
  rw [hz] at h1 h2
  have et := h.made t _ ht trivial
  have es := h.made s _ hs trivial
  have em := h.made m _ hm trivial
  have eq := h.made q _ hq trivial
  have er := h.made r _ hr trivial
  simp only [sem, List.map] at et es em eq er
  have hp : 0 < width z := by unfold Wide at hw; omega
  have ha : (BitVec.ofInt (width z) n).toInt = n := by
    rw [BitVec.toInt_ofInt]
    obtain ⟨k, hk⟩ : ∃ k, width z = k + 1 := ⟨width z - 1, by omega⟩
    rw [hk] at h1 h2 ⊢
    simp only [Nat.add_sub_cancel] at h1 h2
    have : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
    apply Int.bmod_eq_of_le <;> push_cast <;> omega
  have key := congrArg BitVec.toInt (bits_split (BitVec.ofInt (width z) n) (BitVec.ofInt (width z) (size (at' b))))
  rw [et, es, em, eq, er, hn]
  generalize size (at' b) = c at key ⊢
  rw [BitVec.toInt_add, BitVec.toInt_mul, ha, BitVec.toInt_ofInt (i := c), Int.mul_bmod_bmod] at key
  exact @decide_eq_true _ (Classical.propDecidable _) (congrArg V.num key)

theorem sem_world {width f rows at'} (h : Meant width f rows at') : World width rows at' :=
  ⟨fun _ _ hr => sem_fair h hr, fun _ _ hr => sem_exact h hr, fun _ _ hr => sem_narrow h hr, fun _ _ _ _ hr hs => sem_steady h hr hs, fun _ _ _ _ d => sem_splits h d⟩

/-- No world has the facts true and the row `ask` as wanted: true for what a goal
asks, and false for a fact that is to follow from those before it. -/
def Refuted (width : Nat → Nat) (rows : Nat → Option Row) (facts : List Nat) (ask : Nat) (want : Bool := true) : Prop :=
  ∀ at', World width rows at' → ¬((∀ x ∈ facts, yes (at' x) = true) ∧ yes (at' ask) = want)

/-- What a goal asks is its claim denied, so a refuted goal's claim is true
wherever its facts are. -/
theorem refuted_sound {width f rows at' facts ask} {claim : Prop} (h : Refuted width rows facts ask)
    (m : Meant width f rows at') (denied : ¬claim → yes (at' ask) = true)
    (hf : ∀ x ∈ facts, yes (at' x) = true) : claim :=
  Classical.byContradiction fun hc => h at' (sem_world m) ⟨hf, denied hc⟩

/-- A fact that no world has false where those before it are true is true
wherever they are: the ones a goal assumes before it, it assumes too. -/
theorem follows_sound {width f rows at' facts x} (h : Refuted width rows facts x false)
    (m : Meant width f rows at') (hf : ∀ y ∈ facts, yes (at' y) = true) : yes (at' x) = true := by
  rcases e : yes (at' x) with _ | _
  · exact absurd ⟨hf, e⟩ (h at' (sem_world m))
  · rfl

/-- Without its condition on sorts, `same` would be false of what SMT means. -/
theorem sort_needed (width : Nat → Nat) : ∃ (f : Nat → Nat → List V → V) (op : Op) (vs : List V),
    op.Known ∧ sem width f op 1 vs ≠ sem width f op 2 vs :=
  ⟨fun _ s _ => .other s fun _ => 0, .known 0, [], trivial, by simp [sem]⟩

/-- Without `Fits`, `Exact` would be false of what SMT means: the greatest
number of 68 bits and 1 make the least. -/
theorem fits_needed (f : Nat → Nat → List V → V) :
    size (sem (fun _ => 68) f .add 1 [.num (2 ^ 67 - 1), .num 1]) ≠ 2 ^ 67 := by
  simp only [sem, size]
  decide


/-! ### Instances of quantifiers -/

set_option linter.unusedSectionVars false

/-- What the variables, by their rows, stand for. -/
abbrev Env := Nat → V

def put (E : Env) (x : Nat) (v : V) : Env := fun y => if y = x then v else E y

/-- The variables xs, one after the other, stand for vs. -/
def puts (E : Env) : List Nat → List V → Env
  | x :: xs, v :: vs => puts (put E x v) xs vs
  | _, _ => E

/-- Row x is in what row t is made of. -/
inductive Occurs (own : Nat → Option Row) (x : Nat) : Nat → Prop where
  | self : Occurs own x x
  | arg {t r a} : own t = some r → a ∈ r.args → Occurs own x a → Occurs own x t

/-- Values of the sorts that the rows `ts` have. -/
def Typed (In : Nat → V → Prop) (sort : Nat → Nat) : List Nat → List V → Prop
  | [], [] => True
  | t :: ts, v :: vs => In (sort t) v ∧ Typed In sort ts vs
  | _, _ => False

/-- `ev E t` is what SMT means by row t of a function's own when its variables
stand for what E says. A variable is one row. `In` tells the values of a sort. -/
structure Reads (width : Nat → Nat) (f : Nat → Nat → List V → V) (In : Nat → V → Prop)
    (own : Nat → Option Row) (sort : Nat → Nat) (ev : Env → Nat → V) : Prop where
  sorts : ∀ t r, own t = some r → sort t = r.sort
  known : ∀ E t r, own t = some r → r.op.Known → ev E t = sem width f r.op r.sort (r.args.map (ev E))
  bound : ∀ E t r, own t = some r → r.op = .bound → ev E t = E t
  all : ∀ E t n s xs b ps, own t = some ⟨.all n, s, xs ++ b :: ps⟩ → xs.length = n →
    (yes (ev E t) = true ↔ ∀ vs, Typed In sort xs vs → yes (ev (puts E xs vs) b) = true)
  any : ∀ E t n s xs b ps, own t = some ⟨.any n, s, xs ++ b :: ps⟩ → xs.length = n →
    (yes (ev E t) = true ↔ ∃ vs, Typed In sort xs vs ∧ yes (ev (puts E xs vs) b) = true)
  /-- Only the variables in a term matter to it. -/
  local_ : ∀ E E' t, (∀ x, Occurs own x t → E x = E' x) → ev E t = ev E' t
  /-- Terms are well sorted, and the operators keep to the sorts. -/
  typed : ∀ E t r, own t = some r → (∀ x s, own x = some s → s.op = .bound → In s.sort (E x)) → In r.sort (ev E t)
  kept : ∀ t r vs, own t = some r → r.op.Known → Typed In sort r.args vs → In r.sort (sem width f r.op r.sort vs)
  bools : ∀ v, In 0 v ↔ ∃ b, v = .bool b
  bits : ∀ s v, Wide width s → In s v → ∃ n, v = .num n ∧ Held (width s) n
  some_ : ∀ s, ∃ v, In s v

/-- Where a new row comes from: `copy i` is of instance i. -/
inductive Via where
  | own
  | copy (i : Nat)
  | worked
  | given

/-- What Pia.Check.Grown calls `growth`: `own` of the rows are the function's.
`has t b` and `bit i b` are bits of the marks. -/
structure Growth where
  row : Nat → Row
  own : Nat
  rows : Nat
  made : Nat
  via : Nat → Via
  src : Nat → Nat
  has : Nat → Nat → Prop
  quant : Nat → Nat
  at_ : Nat → Nat
  bit : Nat → Nat → Prop
  news : Nat → Prop
  under : Nat → Nat
  nth : Nat → Nat

namespace Growth
variable (g : Growth)

def table (t : Nat) : Option Row := if t < g.own then some (g.row t) else none
def all (t : Nat) : Option Row := if t < g.rows then some (g.row t) else none
def sort (t : Nat) : Nat := (g.row t).sort
def home (i : Nat) : Nat := if g.quant i < g.own then g.quant i else g.src (g.quant i)
def name (i : Nat) : Nat := (g.row (g.home i)).args.getD (g.nth i) 0

def from_ : Nat → Via
  | 0 => .own
  | i + 1 => .copy i

def binds : Op → Nat
  | .all n | .any n => n
  | _ => 0

inductive Image : Nat → Nat → Nat → Prop where
  | same {a} : Image 0 a a
  | put {i} : Image (i + 1) (g.name i) (g.at_ i)
  | copy {i a b} : a ≠ g.name i → g.own ≤ b → g.via b = .copy i → g.src b = a → Image (i + 1) a b
  | under {i a b} : a ≠ g.name i → (∀ c, g.has a c → ¬g.bit i c) → g.under i ≤ i → Image (g.under i) a b → Image (i + 1) a b

inductive Images (e : Nat) : List Nat → List Nat → Prop where
  | nil : Images e [] []
  | cons {a b as bs} : g.Image e a b → Images e as bs → Images e (a :: as) (b :: bs)

inductive Before (t : Nat) : Nat → Prop where
  | zero : Before t 0
  | next {i} : g.at_ i < t → g.under i ≤ i → Before t (g.under i) → Before t (i + 1)

/-- `new_row`. -/
structure NewRow (t i : Nat) : Prop where
  made : i < g.made
  src : g.src t < g.own
  op : (g.row t).op = (g.row (g.src t)).op
  sort : (g.row t).sort = (g.row (g.src t)).sort
  is : if g.src t = g.name i then g.news i ∧ g.at_ i = t ∧ g.Before t (g.under i)
    else g.Before t (i + 1) ∧ g.Images (i + 1) (g.row (g.src t)).args (g.row t).args

/-- `made_row`. -/
def MadeRow (t : Nat) : Prop :=
  (g.row t).op ∈ [Op.implies, .eq, .or] ∧ (g.row t).args.length = 2 ∧ (g.row t).sort = 0 ∨
  (g.row t).op.Known ∧ g.src t < g.own ∧ (g.row t).op = (g.row (g.src t)).op ∧
    (g.row t).sort = (g.row (g.src t)).sort ∧ (g.row t).args.map g.sort = (g.row (g.src t)).args.map g.sort

/-- `good_row`. -/
structure GoodRow (t i : Nat) (l r : Nat) : Prop where
  made : i < g.made
  is : g.row t = ⟨.implies, 0, [l, r]⟩
  last : g.nth i + 1 = binds (g.row (g.home i)).op
  fresh : g.news i → g.own ≤ g.at_ i ∧ g.via (g.at_ i) = .copy i ∧ g.src (g.at_ i) = g.name i
  one : ∀ n, (g.row (g.home i)).op = .any n → n = 1
  way : (g.news i ↔ ∃ n, (g.row (g.home i)).op = .any n) ∧
      l = g.quant i ∧ g.Image (i + 1) ((g.row (g.home i)).args.getD (g.nth i + 1) 0) r ∨
    ¬(g.news i ↔ ∃ n, (g.row (g.home i)).op = .any n) ∧
      r = g.quant i ∧ g.Image (i + 1) ((g.row (g.home i)).args.getD (g.nth i + 1) 0) l

/-- `instance`. -/
structure Instance (i : Nat) : Prop where
  home : g.home i < g.own
  quant : g.quant i < g.rows
  at_ : g.at_ i < g.rows
  nth : g.nth i < binds (g.row (g.home i)).op
  args : binds (g.row (g.home i)).op < (g.row (g.home i)).args.length
  bound : (g.row (g.name i)).op = .bound
  mark : ∃ c, g.has (g.name i) c ∧ g.bit i c
  sort : g.sort (g.at_ i) = g.sort (g.name i)
  under : g.under i ≤ i
  chain : if g.nth i = 0 then g.via (g.quant i) = from_ (g.under i)
    else ∃ j, g.under i = j + 1 ∧ g.quant j = g.quant i ∧ g.nth j + 1 = g.nth i ∧ ¬g.news i ∧ ¬g.news j

/-- What arrays are, for the operators `sel`, `sto` and `con` of a function's own
rows: an element of what a store gives, and of an array of one element. -/
structure Arrays (width : Nat → Nat) (f : Nat → Nat → List V → V) (In : Nat → V → Prop) (sel sto con : Nat → Prop) : Prop where
  hit : ∀ p q x y a j b i w, p < g.own → q < g.own → sel x → sto y →
    (g.row p).op = .known x → (g.row p).args = [a, j] → (g.row q).op = .known y → (g.row q).args = [b, i, w] →
    (g.row q).sort = g.sort a →
    ∀ A I W, In (g.sort b) A → In (g.sort i) I → In (g.sort w) W →
      f x (g.sort p) [f y (g.sort q) [A, I, W], I] = W
  miss : ∀ p q r x y z a j b i w a' j', p < g.own → q < g.own → r < g.own → sel x → sto y → sel z →
    (g.row p).op = .known x → (g.row p).args = [a, j] → (g.row q).op = .known y → (g.row q).args = [b, i, w] →
    (g.row r).op = .known z → (g.row r).args = [a', j'] →
    (g.row q).sort = g.sort a → g.sort b = g.sort a' → g.sort j = g.sort j' →
    ∀ A I W J, In (g.sort b) A → In (g.sort i) I → In (g.sort w) W → In (g.sort j) J → I ≠ J →
      f x (g.sort p) [f y (g.sort q) [A, I, W], J] = f z (g.sort r) [A, J]
  one : ∀ p q x y a j w, p < g.own → q < g.own → sel x → con y →
    (g.row p).op = .known x → (g.row p).args = [a, j] → (g.row q).op = .known y → (g.row q).args = [w] →
    (g.row q).sort = g.sort a →
    ∀ W J, In (g.sort w) W → In (g.sort j) J → f x (g.sort p) [f y (g.sort q) [W], J] = W

/-- `law_row`. -/
inductive LawRow (sel sto con : Nat → Prop) (t : Nat) : Prop where
  | one {u v s j x y} : g.row t = ⟨.eq, 0, [u, v]⟩ → sel x → con y →
      (g.row u).op = .known x → (g.row u).args = [s, j] → (g.row s).op = .known y → (g.row s).args = [v] → LawRow sel sto con t
  | hit {e q u v s j x y a i} : g.row t = ⟨.implies, 0, [e, q]⟩ → (g.row e).op = .eq → (g.row e).args = [i, j] →
      (g.row q).op = .eq → (g.row q).args = [u, v] → sel x → sto y →
      (g.row u).op = .known x → (g.row u).args = [s, j] → (g.row s).op = .known y → (g.row s).args = [a, i, v] → LawRow sel sto con t
  | miss {e q u v s j x y z a i w} : g.row t = ⟨.or, 0, [e, q]⟩ → (g.row e).op = .eq → (g.row e).args = [i, j] →
      (g.row q).op = .eq → (g.row q).args = [u, v] → sel x → sto y → sel z →
      (g.row u).op = .known x → (g.row u).args = [s, j] → (g.row s).op = .known y → (g.row s).args = [a, i, w] →
      (g.row v).op = .known z → (g.row v).args = [a, j] → LawRow sel sto con t

/-- `grown`. -/
structure Grown (sel sto con : Nat → Prop) : Prop where
  own_le : g.own ≤ g.rows
  own_via : ∀ t, t < g.own → g.via t = .own
  own_args : ∀ t a, t < g.own → a ∈ (g.row t).args → a < t ∧ ∀ c, g.has a c → g.has t c
  early : ∀ t a, g.own ≤ t → t < g.rows → a ∈ (g.row t).args → a < t
  new : ∀ t, g.own ≤ t → t < g.rows → g.via t ≠ .own
  copy : ∀ t i, g.own ≤ t → t < g.rows → g.via t = .copy i → g.NewRow t i
  worked : ∀ t, g.own ≤ t → t < g.rows → g.via t = .worked → g.MadeRow t
  given : ∀ t, g.own ≤ t → t < g.rows → g.via t = .given → (∃ i l r, g.GoodRow t i l r) ∨ g.LawRow sel sto con t
  inst : ∀ i, i < g.made → g.Instance i

/-! What the rows of a grown table stand for. -/
section
variable (width : Nat → Nat) (f : Nat → Nat → List V → V) (In : Nat → V → Prop) (ev : Env → Nat → V) (E₀ : Env)

/-- What the variables stand for in the rows of instance e - 1. -/
def envs (at' : Nat → V) : Nat → Env
  | 0 => E₀
  | i + 1 => if _h : g.under i ≤ i then put (envs at' (g.under i)) (g.name i) (at' (g.at_ i)) else E₀
termination_by e => e

def body (i : Nat) : Nat := (g.row (g.home i)).args.getD (g.nth i + 1) 0

/-- The value that instance i has a new constant for. -/
def Tells (E : Env) (i : Nat) (v : V) : Prop :=
  In (g.sort (g.name i)) v ∧
    (yes (ev (put E (g.name i) v) (g.body i)) = true ↔ ∃ n, (g.row (g.home i)).op = .any n)

open Classical in
noncomputable def witness (E : Env) (i : Nat) : V :=
  if h : ∃ v, g.Tells In ev E i v then h.choose
  else if h : ∃ v, In (g.sort (g.name i)) v then h.choose else .bool true

open Classical in
noncomputable def step (at' : Nat → V) (t : Nat) : V :=
  if t < g.own then ev E₀ t else
  match g.via t with
  | .own => ev E₀ t
  | .copy i => if g.src t = g.name i then g.witness In ev (g.envs E₀ at' (g.under i)) i else ev (g.envs E₀ at' (i + 1)) (g.src t)
  | .worked => sem width f (g.row t).op (g.row t).sort ((g.row t).args.map at')
  | .given => .bool true

noncomputable def val (t : Nat) : V :=
  g.step width f In ev E₀ (fun s => if _h : s < t then val s else .bool false) t
termination_by t

end

def cut (at' : Nat → V) (t : Nat) : Nat → V := fun s => if s < t then at' s else .bool false

section
variable {g} {width : Nat → Nat} {f : Nat → Nat → List V → V} {In : Nat → V → Prop} {ev : Env → Nat → V} {E₀ : Env}
  {sel sto con : Nat → Prop}

theorem val_eq (t : Nat) : g.val width f In ev E₀ t = g.step width f In ev E₀ (cut (g.val width f In ev E₀) t) t := by
  rw [val]; rfl

theorem envs_cut {at' : Nat → V} {t e : Nat} (h : g.Before t e) : g.envs E₀ (cut at' t) e = g.envs E₀ at' e := by
  induction h with
  | zero => simp [envs]
  | next h1 h2 _ ih => rw [envs, envs, dite_eq_left h2, dite_eq_left h2, ih]; simp [cut, h1]

theorem table_some {t : Nat} {r : Row} (h : g.table t = some r) : t < g.own ∧ g.row t = r := by
  unfold table at h; split at h <;> simp_all

theorem table_of {t : Nat} (h : t < g.own) : g.table t = some (g.row t) := by simp [table, h]

variable (G : g.Grown sel sto con) (R : Reads width f In g.table g.sort ev)
include G

theorem occurs_has {x t : Nat} (h : Occurs g.table x t) {c : Nat} (hx : g.has x c) : g.has t c := by
  induction h with
  | self => exact hx
  | arg h1 h2 _ ih =>
    obtain ⟨h3, h4⟩ := table_some h1
    subst h4
    exact (G.own_args _ _ h3 h2).2 c ih

theorem occurs_lt {x t : Nat} (h : Occurs g.table x t) : x ≤ t := by
  induction h with
  | self => exact Nat.le_refl _
  | arg h1 h2 _ ih =>
    obtain ⟨h3, h4⟩ := table_some h1
    subst h4
    have := (G.own_args _ _ h3 h2).1
    omega

theorem name_lt {i : Nat} (hi : i < g.made) : g.name i < g.own := by
  have I := G.inst i hi
  have h1 : g.nth i < (g.row (g.home i)).args.length := Nat.lt_trans I.nth I.args
  have h2 : g.name i ∈ (g.row (g.home i)).args := by
    unfold name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; exact List.getElem_mem h1
  have := (G.own_args _ _ I.home h2).1
  have := I.home
  omega

include R

/-- Local: a variable that is not in a row does not matter to it. -/
theorem ev_put {E : Env} {i a : Nat} {v : V} (hi : i < g.made) (h : ∀ c, g.has a c → ¬g.bit i c) :
    ev (put E (g.name i) v) a = ev E a := by
  apply R.local_
  intro x hx
  unfold put
  split
  · rename_i he
    subst he
    obtain ⟨c, h1, h2⟩ := (G.inst i hi).mark
    exact absurd h2 (h c (occurs_has G hx h1))
  · rfl

theorem ev_name {E : Env} {i : Nat} (hi : i < g.made) : ev E (g.name i) = E (g.name i) :=
  R.bound E _ _ (table_of (name_lt G hi)) (G.inst i hi).bound

local notation "V!" => g.val width f In ev E₀

theorem val_own {t : Nat} (h : t < g.own) : V! t = ev E₀ t := by
  rw [val_eq]; simp [step, h]

theorem val_fresh {t i : Nat} (h0 : g.own ≤ t) (h1 : t < g.rows) (hv : g.via t = .copy i) (hn : g.src t = g.name i) :
    V! t = g.witness In ev (g.envs E₀ V! (g.under i)) i := by
  have N := G.copy t i h0 h1 hv
  have hb := N.is
  rw [ite_eq_left hn] at hb
  rw [val_eq]; simp only [step, hv, hn, ite_eq_right (Nat.not_lt.mpr h0), ite_true]
  rw [envs_cut hb.2.2]

theorem val_copy {t i : Nat} (h0 : g.own ≤ t) (h1 : t < g.rows) (hv : g.via t = .copy i) (hn : g.src t ≠ g.name i) :
    V! t = ev (g.envs E₀ V! (i + 1)) (g.src t) := by
  have N := G.copy t i h0 h1 hv
  have hb := N.is
  rw [ite_eq_right hn] at hb
  rw [val_eq]; simp only [step, hv, hn, ite_eq_right (Nat.not_lt.mpr h0), ite_false]
  rw [envs_cut hb.1]

theorem image_val {e a b : Nat} (h : g.Image e a b) (he : e ≤ g.made) (ha : a < g.own) (hb : b < g.rows) :
    V! b = ev (g.envs E₀ V! e) a := by
  induction h with
  | same => rw [val_own G R ha, envs]
  | put =>
    rename_i i
    rw [ev_name G R he, envs, dite_eq_left (G.inst i he).under]; simp [put]
  | copy h1 h2 h3 h4 =>
    subst h4
    exact val_copy G R h2 hb h3 h1
  | under h1 h2 h3 _ ih =>
    rename_i i a b _
    rw [ih (by omega) ha hb, envs, dite_eq_left h3, ev_put G R he h2]

theorem images_val {e : Nat} {as bs : List Nat} (h : g.Images e as bs) (he : e ≤ g.made)
    (ha : ∀ a ∈ as, a < g.own) (hb : ∀ b ∈ bs, b < g.rows) : bs.map V! = as.map (ev (g.envs E₀ V! e)) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at *
    rw [image_val G R h1 he ha.1 hb.1, ih ha.2 hb.2]

theorem image_sort {e a b : Nat} (h : g.Image e a b) (he : e ≤ g.made) (hb : b < g.rows) : g.sort b = g.sort a := by
  induction h with
  | same => rfl
  | put => exact (G.inst _ he).sort
  | copy h1 h2 h3 h4 => subst h4; exact (G.copy _ _ h2 hb h3).sort
  | under _ _ h3 _ ih => exact ih (by omega) hb

theorem images_sort {e : Nat} {as bs : List Nat} (h : g.Images e as bs) (he : e ≤ g.made)
    (hb : ∀ b ∈ bs, b < g.rows) : bs.map g.sort = as.map g.sort := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at *
    rw [image_sort G R h1 he hb.1, ih hb.2]

theorem args_lt {t a : Nat} (h : t < g.rows) (ha : a ∈ (g.row t).args) : a < t := by
  by_cases h0 : t < g.own
  · exact (G.own_args t a h0 ha).1
  · exact G.early t a (Nat.not_lt.mp h0) h ha

/-- An operator's value is what it makes of its arguments'. -/
theorem val_known {t : Nat} (h : t < g.rows) (hk : (g.row t).op.Known) (hg : t < g.own ∨ g.via t ≠ .given) :
    V! t = sem width f (g.row t).op (g.row t).sort ((g.row t).args.map V!) := by
  by_cases h0 : t < g.own
  · rw [val_own G R h0, R.known E₀ t _ (table_of h0) hk]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact (val_own G R (Nat.lt_trans (args_lt G R h ha) h0)).symm
  have h1 := Nat.not_lt.mp h0
  match hv : g.via t with
  | .own => exact absurd hv (G.new t h1 h)
  | .given => simp_all
  | .worked =>
    rw [val_eq]; simp only [step, hv, ite_eq_right h0]
    congr 1
    apply List.map_congr_left
    intro a ha
    simp [cut, args_lt G R h ha]
  | .copy i =>
    have N := G.copy t i h1 h hv
    have hn : g.src t ≠ g.name i := by
      intro he
      have := (G.inst i N.made).bound
      rw [N.op, he, this] at hk
      exact hk
    have hb := N.is
    rw [ite_eq_right hn] at hb
    rw [val_copy G R h1 h hv hn, R.known _ _ _ (table_of N.src) (N.op ▸ hk), N.op, N.sort,
      images_val G R hb.2 N.made (fun a ha => Nat.lt_trans (args_lt G R (Nat.lt_of_lt_of_le N.src G.own_le) ha) N.src)
        (fun b hb => Nat.lt_trans (args_lt G R h hb) h)]

def Fine (g : Growth) (In : Nat → V → Prop) (E : Env) : Prop := ∀ x s, g.table x = some s → s.op = .bound → In s.sort (E x)

theorem fine_put {E : Env} {i : Nat} {v : V} (h : Fine g In E) (hv : In (g.sort (g.name i)) v) : Fine g In (put E (g.name i) v) := by
  intro x s hs ho
  unfold put
  split
  · rename_i he
    subst he
    rw [← (table_some hs).2]; exact hv
  · exact h x s hs ho

theorem envs_fine_at {t e : Nat} (hE : Fine g In E₀) (h : ∀ s, s < t → s < g.rows → In (g.sort s) (V! s)) (hb : g.Before t e)
    (he : e ≤ g.made) : Fine g In (g.envs E₀ V! e) := by
  induction hb with
  | zero => rw [envs]; exact hE
  | next h1 h2 _ ih =>
    rw [envs, dite_eq_left h2]
    have I := G.inst _ he
    exact fine_put G R (ih (by omega)) (I.sort ▸ h _ h1 I.at_)

theorem typed_map {ts us : List Nat} (h : us.map g.sort = ts.map g.sort) (hu : ∀ a ∈ us, In (g.sort a) (V! a)) :
    Typed In g.sort ts (us.map V!) := by
  induction ts generalizing us with
  | nil => cases us <;> simp_all [Typed]
  | cons t ts ih =>
    cases us with
    | nil => simp at h
    | cons u us =>
      simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp] at *
      exact ⟨h.1 ▸ hu.1, ih h.2 hu.2⟩

theorem ev_typed {E : Env} {t : Nat} (h : t < g.own) (hE : Fine g In E) : In (g.sort t) (ev E t) :=
  R.typed E t _ (table_of h) hE

theorem given_sort {t : Nat} (h0 : g.own ≤ t) (h : t < g.rows) (hv : g.via t = .given) : g.sort t = 0 := by
  unfold sort
  rcases G.given t h0 h hv with ⟨i, l, r, hr⟩ | hr
  · rw [hr.is]
  · cases hr with
    | one h1 | hit h1 | miss h1 => rw [h1]

theorem val_given {t : Nat} (h0 : g.own ≤ t) (hv : g.via t = .given) : V! t = .bool true := by
  rw [val_eq]; simp [step, hv, Nat.not_lt.mpr h0]

/-- Each row's value is one of its sort. -/
theorem val_typed (hE : Fine g In E₀) (t : Nat) (h : t < g.rows) : In (g.sort t) (V! t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
  by_cases h0 : t < g.own
  · rw [val_own G R h0]; exact ev_typed G R h0 hE
  have h1 := Nat.not_lt.mp h0
  match hv : g.via t with
  | .own => exact absurd hv (G.new t h1 h)
  | .given => rw [given_sort G R h1 h hv, val_given G R h1 hv, R.bools]; exact ⟨_, rfl⟩
  | .worked =>
    rcases G.worked t h1 h hv with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5, h6⟩
    · have hk : (g.row t).op.Known := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2 | h2 <;> rw [h2] <;> trivial
      rw [val_known G R h hk (.inr (by simp [hv])), show g.sort t = 0 from h4, R.bools]
      match ha : (g.row t).args, h3 with
      | [a, b], _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2 | h2 <;> rw [h2] <;> exact ⟨_, rfl⟩
    · rw [val_known G R h h2 (.inr (by simp [hv])), show g.sort t = (g.row (g.src t)).sort from h5, h4, h5]
      exact R.kept _ _ _ (table_of h3) (h4 ▸ h2) (typed_map G R h6 (fun a ha =>
        ih a (args_lt G R h ha) (Nat.lt_trans (args_lt G R h ha) h)))
  | .copy i =>
    have N := G.copy t i h1 h hv
    have hb := N.is
    rw [show g.sort t = g.sort (g.src t) from N.sort]
    have hm := N.made
    by_cases hn : g.src t = g.name i
    · rw [val_fresh G R h1 h hv hn, hn]
      unfold witness
      split
      · rename_i hw; exact hw.choose_spec.1
      · rename_i hw
        rw [dite_eq_left (R.some_ _)]
        exact (R.some_ (g.sort (g.name i))).choose_spec
    · rw [ite_eq_right hn] at hb
      rw [val_copy G R h1 h hv hn]
      exact ev_typed G R N.src (envs_fine_at G R hE ih hb.1 hm)

theorem envs_fine (hE : Fine g In E₀) (e : Nat) (he : e ≤ g.made) : Fine g In (g.envs E₀ V! e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
  match e with
  | 0 => rw [envs]; exact hE
  | i + 1 =>
    have I := G.inst i he
    have := I.under
    rw [envs, dite_eq_left I.under]
    exact fine_put G R (ih _ (by omega) (by omega)) (I.sort ▸ val_typed G R hE _ I.at_)

theorem puts_snoc {E : Env} {xs : List Nat} {vs : List V} {x : Nat} {v : V} (h : Typed In g.sort xs vs) :
    puts E (xs ++ [x]) (vs ++ [v]) = put (puts E xs vs) x v := by
  induction xs generalizing E vs with
  | nil => cases vs <;> simp_all [Typed, puts]
  | cons y xs ih =>
    cases vs with
    | nil => simp [Typed] at h
    | cons w vs => exact ih h.2

theorem typed_snoc {xs : List Nat} {vs : List V} {x : Nat} {v : V} (h : Typed In g.sort xs vs) (hv : In (g.sort x) v) :
    Typed In g.sort (xs ++ [x]) (vs ++ [v]) := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp_all [Typed]
  | cons y xs ih =>
    cases vs with
    | nil => simp [Typed] at h
    | cons w vs => exact ⟨h.1, ih h.2⟩

theorem args_take {i : Nat} (hi : i < g.made) :
    (g.row (g.home i)).args.take (g.nth i + 1) = (g.row (g.home i)).args.take (g.nth i) ++ [g.name i] := by
  have I := G.inst i hi
  have h1 : g.nth i < (g.row (g.home i)).args.length := Nat.lt_trans I.nth I.args
  rw [List.take_succ_eq_append_getElem h1]
  unfold name
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl

theorem quant_val {i : Nat} (hi : i < g.made) (h0 : g.nth i = 0) : V! (g.quant i) = ev (g.envs E₀ V! (g.under i)) (g.home i) := by
  have I := G.inst i hi
  have hc := I.chain
  have hu := I.under
  have hh := I.home
  have hs := I.nth
  rw [ite_eq_left h0] at hc
  by_cases hq : g.quant i < g.own
  · have : g.home i = g.quant i := by simp [home, hq]
    rw [G.own_via _ hq] at hc
    rw [this, val_own G R hq]
    match hx : g.under i with
    | 0 => rw [envs]
    | j + 1 => rw [hx] at hc; simp [from_] at hc
  · have he : g.home i = g.src (g.quant i) := by simp [home, hq]
    rw [he] at hh hs ⊢
    match hx : g.under i with
    | 0 => rw [hx] at hc; exact absurd hc (G.new _ (Nat.not_lt.mp hq) I.quant)
    | j + 1 =>
      rw [hx] at hc
      apply val_copy G R (Nat.not_lt.mp hq) I.quant hc
      intro hn
      rw [hn, (G.inst j (by omega)).bound] at hs
      exact absurd hs (Nat.not_lt_zero _)

/-- The rows of instance i stand for the body of its quantifier, with values
for the variables so far, where the quantifier has the value of its row. -/
theorem chain (hE : Fine g In E₀) (i : Nat) (hi : i < g.made) : ∃ E vs, Typed In g.sort ((g.row (g.home i)).args.take (g.nth i + 1)) vs ∧
    V! (g.quant i) = ev E (g.home i) ∧ g.envs E₀ V! (i + 1) = puts E ((g.row (g.home i)).args.take (g.nth i + 1)) vs := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  have I := G.inst i hi
  have hv : In (g.sort (g.name i)) (V! (g.at_ i)) := I.sort ▸ val_typed G R hE _ I.at_
  have hc := I.chain
  by_cases h0 : g.nth i = 0
  · refine ⟨g.envs E₀ V! (g.under i), [V! (g.at_ i)], ?_, quant_val G R hi h0, ?_⟩
    · rw [args_take G R hi, h0]; exact ⟨hv, trivial⟩
    · rw [args_take G R hi, h0, envs, dite_eq_left I.under]; rfl
  · rw [ite_eq_right h0] at hc
    obtain ⟨j, h1, h2, h3, _, _⟩ := hc
    have hu := I.under
    obtain ⟨E, vs, h4, h5, h6⟩ := ih j (by omega) (by omega)
    have hh : g.home j = g.home i := by unfold home; rw [h2]
    rw [hh, h3] at h4 h6
    rw [hh, h2] at h5
    refine ⟨E, vs ++ [V! (g.at_ i)], ?_, h5, ?_⟩
    · rw [args_take G R hi]; exact typed_snoc G R h4 hv
    · rw [args_take G R hi, puts_snoc G R h4, envs, dite_eq_left hu, h1, h6]

theorem split_args {i : Nat} (hi : i < g.made) (hl : g.nth i + 1 = binds (g.row (g.home i)).op) :
    (g.row (g.home i)).args = (g.row (g.home i)).args.take (g.nth i + 1) ++ g.body i :: (g.row (g.home i)).args.drop (g.nth i + 1 + 1) ∧
    ((g.row (g.home i)).args.take (g.nth i + 1)).length = g.nth i + 1 ∧ g.body i < g.own := by
  have I := G.inst i hi
  have h1 : g.nth i + 1 < (g.row (g.home i)).args.length := hl ▸ I.args
  have hb : g.body i = (g.row (g.home i)).args[g.nth i + 1] := by
    unfold body; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  refine ⟨?_, by rw [List.length_take]; omega, ?_⟩
  · rw [hb, List.getElem_cons_drop, List.take_append_drop]
  · have := (G.own_args _ (g.body i) I.home (by rw [hb]; exact List.getElem_mem h1)).1
    have := I.home
    omega

theorem all_iff {i n : Nat} {E : Env} (hi : i < g.made) (ho : (g.row (g.home i)).op = .all n) (hl : g.nth i + 1 = binds (g.row (g.home i)).op) :
    yes (ev E (g.home i)) = true ↔ ∀ vs, Typed In g.sort ((g.row (g.home i)).args.take (g.nth i + 1)) vs →
      yes (ev (puts E ((g.row (g.home i)).args.take (g.nth i + 1)) vs) (g.body i)) = true := by
  obtain ⟨h1, h2, _⟩ := split_args G R hi hl
  apply R.all E _ n (g.row (g.home i)).sort _ _ ((g.row (g.home i)).args.drop (g.nth i + 1 + 1))
  · rw [table_of (G.inst i hi).home, ← h1, ← ho]
  · rw [h2, hl, ho]; rfl

theorem any_iff {i n : Nat} {E : Env} (hi : i < g.made) (ho : (g.row (g.home i)).op = .any n) (hl : g.nth i + 1 = binds (g.row (g.home i)).op) :
    yes (ev E (g.home i)) = true ↔ ∃ vs, Typed In g.sort ((g.row (g.home i)).args.take (g.nth i + 1)) vs ∧
      yes (ev (puts E ((g.row (g.home i)).args.take (g.nth i + 1)) vs) (g.body i)) = true := by
  obtain ⟨h1, h2, _⟩ := split_args G R hi hl
  apply R.any E _ n (g.row (g.home i)).sort _ _ ((g.row (g.home i)).args.drop (g.nth i + 1 + 1))
  · rw [table_of (G.inst i hi).home, ← h1, ← ho]
  · rw [h2, hl, ho]; rfl

theorem witness_tells {E : Env} {i : Nat} (h : ∃ v, g.Tells In ev E i v) : g.Tells In ev E i (g.witness In ev E i) := by
  unfold witness; rw [dite_eq_left h]; exact h.choose_spec

/-- A new constant is what its quantifier turns on. -/
theorem news_val {t i l r : Nat} (H : g.GoodRow t i l r) (hn : g.news i) :
    (∃ v, g.Tells In ev (g.envs E₀ V! (g.under i)) i v) → (yes (ev (g.envs E₀ V! (i + 1)) (g.body i)) = true ↔ ∃ n, (g.row (g.home i)).op = .any n) := by
  intro h
  have I := G.inst i H.made
  obtain ⟨h1, h2, h3⟩ := H.fresh hn
  rw [envs, dite_eq_left I.under, val_fresh G R h1 I.at_ h2 h3]
  exact (witness_tells G R h).2

theorem good_val (hE : Fine g In E₀) {t i l r : Nat} (H : g.GoodRow t i l r) (ht : g.own ≤ t) (hr : t < g.rows) :
    (!yes (V! l) || yes (V! r)) = true := by
  have hi := H.made
  have I := G.inst i hi
  have hl := H.last
  have hx : ∀ x, x ∈ [l, r] → x < g.rows := fun x hx => Nat.lt_trans (G.early t x ht hr (by rw [H.is]; exact hx)) hr
  have hlr := hx l (by simp)
  have hrr := hx r (by simp)
  obtain ⟨_, _, hb⟩ := split_args G R hi hl
  obtain ⟨E, vs, h1, h2, h3⟩ := chain G R hE i hi
  have nth0 : g.news i → g.nth i = 0 := by
    intro hn
    have hc := I.chain
    split at hc
    · assumption
    · obtain ⟨_, _, _, _, h, _⟩ := hc; exact absurd hn h
  rcases H.way with ⟨hw, rfl, him⟩ | ⟨hw, rfl, him⟩
  · rw [image_val G R him hi hb hrr]
    change (!yes (V! (g.quant i)) || yes (ev _ (g.body i))) = true
    cases hq : yes (V! (g.quant i)) with
    | false => rfl
    | true =>
    simp only [Bool.not_true, Bool.false_or]
    by_cases hn : g.news i
    · obtain ⟨n, ho⟩ := hw.mp hn
      rw [news_val G R H hn]
      · exact ⟨n, ho⟩
      · rw [quant_val G R hi (nth0 hn), any_iff G R hi ho hl, args_take G R hi, nth0 hn] at hq
        obtain ⟨ws, h4, h5⟩ := hq
        match ws, h4 with
        | [w], h4 => exact ⟨w, h4.1, fun _ => ⟨n, ho⟩, fun _ => h5⟩
    · match ho : (g.row (g.home i)).op with
      | .any n => exact absurd (hw.mpr ⟨n, ho⟩) hn
      | .all n => rw [h2, all_iff G R hi ho hl] at hq; rw [h3]; exact hq vs h1
      | .tru | .fls | .not | .and | .or | .implies | .eq | .ite | .le | .lt | .gt | .ge | .add | .neg | .mul | .work _
      | .lit _ | .known _ | .unknown _ | .bound => rw [ho] at hl; simp [binds] at hl
  · rw [image_val G R him hi hb hlr]
    change (!yes (ev _ (g.body i)) || yes (V! (g.quant i))) = true
    cases hq : yes (V! (g.quant i)) with
    | true => simp
    | false =>
    have hq : ¬ yes (V! (g.quant i)) = true := by simp [hq]
    simp only [Bool.or_false, Bool.not_eq_true']
    by_cases hn : g.news i
    · have ha : ¬ ∃ n, (g.row (g.home i)).op = .any n := fun h => hw ⟨fun _ => h, fun _ => hn⟩
      rw [Bool.eq_false_iff, ne_eq, news_val G R H hn]
      · exact ha
      · match ho : (g.row (g.home i)).op with
        | .any n => exact absurd ⟨n, ho⟩ ha
        | .all n =>
          rw [quant_val G R hi (nth0 hn), all_iff G R hi ho hl, args_take G R hi, nth0 hn] at hq
          simp only [Classical.not_forall] at hq
          obtain ⟨ws, h4, h5⟩ := hq
          match ws, h4 with
          | [w], h4 => exact ⟨w, h4.1, fun h => absurd h h5, fun h => absurd h ha⟩
        | .tru | .fls | .not | .and | .or | .implies | .eq | .ite | .le | .lt | .gt | .ge | .add | .neg | .mul | .work _
        | .lit _ | .known _ | .unknown _ | .bound => rw [ho] at hl; simp [binds] at hl
    · have ha : ∃ n, (g.row (g.home i)).op = .any n := Classical.byContradiction fun h => hw ⟨fun h' => absurd h' hn, fun h' => absurd h' h⟩
      obtain ⟨n, ho⟩ := ha
      rw [Bool.eq_false_iff]
      intro hy
      rw [h2, any_iff G R hi ho hl] at hq
      exact hq ⟨vs, h1, h3 ▸ hy⟩

theorem not_given {t k : Nat} (h : t < g.rows) (hk : (g.row t).op = .known k) : t < g.own ∨ g.via t ≠ .given := by
  by_cases h0 : t < g.own
  · exact .inl h0
  refine .inr fun hv => ?_
  rcases G.given t (Nat.not_lt.mp h0) h hv with ⟨_, _, _, hr⟩ | hr
  · rw [hr.is] at hk; simp at hk
  · cases hr with
    | one h1 | hit h1 | miss h1 => rw [h1] at hk; simp at hk

/-- A row of an operator that the solver does not know is like one of the
function's own. -/
theorem kin {t k : Nat} (h : t < g.rows) (hk : (g.row t).op = .known k) :
    ∃ p, p < g.own ∧ (g.row p).op = .known k ∧ (g.row t).sort = (g.row p).sort ∧ (g.row t).args.map g.sort = (g.row p).args.map g.sort := by
  by_cases h0 : t < g.own
  · exact ⟨t, h0, hk, rfl, rfl⟩
  have h1 := Nat.not_lt.mp h0
  match hv : g.via t with
  | .own => exact absurd hv (G.new t h1 h)
  | .given => rcases not_given G R h hk with h | h <;> contradiction
  | .worked =>
    rcases G.worked t h1 h hv with ⟨h2, _⟩ | ⟨_, h3, h4, h5, h6⟩
    · rw [hk] at h2; simp at h2
    · exact ⟨_, h3, h4 ▸ hk, h5, h6⟩
  | .copy i =>
    have N := G.copy t i h1 h hv
    have hb := N.is
    have hn : g.src t ≠ g.name i := by
      intro he
      have := (G.inst i N.made).bound
      rw [N.op, he, this] at hk
      simp at hk
    rw [ite_eq_right hn] at hb
    exact ⟨_, N.src, N.op ▸ hk, N.sort, images_sort G R hb.2 N.made (fun b hb => Nat.lt_trans (args_lt G R h hb) h)⟩

theorem val_name {t k : Nat} (h : t < g.rows) (hk : (g.row t).op = .known k) :
    V! t = f k (g.row t).sort ((g.row t).args.map V!) := by
  rw [val_known G R h (by rw [hk]; trivial) (not_given G R h hk), hk]; rfl

variable (A : g.Arrays width f In sel sto con)
include A

/-- What an array of one element has. -/
theorem one_val (hE : Fine g In E₀) {u v s j x y : Nat} (hu : u < g.rows) (hx : sel x) (hy : con y)
    (h1 : (g.row u).op = .known x) (h2 : (g.row u).args = [s, j]) (h3 : (g.row s).op = .known y) (h4 : (g.row s).args = [v]) :
    V! u = V! v := by
  have hs : s < g.rows := Nat.lt_trans (args_lt G R hu (by simp [h2])) hu
  have hj : j < g.rows := Nat.lt_trans (args_lt G R hu (by simp [h2])) hu
  have hv : v < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  obtain ⟨p, p1, p2, p3, p4⟩ := kin G R hu h1
  obtain ⟨q, q1, q2, q3, q4⟩ := kin G R hs h3
  rw [h2] at p4
  rw [h4] at q4
  match hp : (g.row p).args, hq : (g.row q).args with
  | [a, j'], [w] =>
    rw [hp] at p4; rw [hq] at q4
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at p4 q4
    rw [val_name G R hu h1, h2]
    simp only [List.map_cons, List.map_nil]
    rw [val_name G R hs h3, h4, p3, q3]
    exact A.one p q x y a j' w p1 q1 hx hy p2 hp q2 hq (q3 ▸ p4.1) _ _ (q4 ▸ val_typed G R hE v hv) (p4.2 ▸ val_typed G R hE j hj)
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => rw [hp] at p4; simp at p4
  | _, [] | _, _ :: _ :: _ => rw [hq] at q4; simp at q4

/-- What an array that a store gives has at the index stored at. -/
theorem hit_val (hE : Fine g In E₀) {u s j x y a i w : Nat} (hu : u < g.rows) (hx : sel x) (hy : sto y)
    (h1 : (g.row u).op = .known x) (h2 : (g.row u).args = [s, j]) (h3 : (g.row s).op = .known y) (h4 : (g.row s).args = [a, i, w])
    (hij : V! i = V! j) : V! u = V! w := by
  have hs : s < g.rows := Nat.lt_trans (args_lt G R hu (by simp [h2])) hu
  have ha : a < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  have hi : i < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  have hw : w < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  obtain ⟨p, p1, p2, p3, p4⟩ := kin G R hu h1
  obtain ⟨q, q1, q2, q3, q4⟩ := kin G R hs h3
  rw [h2] at p4
  rw [h4] at q4
  match hp : (g.row p).args, hq : (g.row q).args with
  | [a₁, j₁], [b, i', w'] =>
    rw [hp] at p4; rw [hq] at q4
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at p4 q4
    rw [val_name G R hu h1, h2]
    simp only [List.map_cons, List.map_nil]
    rw [val_name G R hs h3, h4, p3, q3, ← hij]
    exact A.hit p q x y a₁ j₁ b i' w' p1 q1 hx hy p2 hp q2 hq (q3 ▸ p4.1) _ _ _
      (q4.1 ▸ val_typed G R hE a ha) (q4.2.1 ▸ val_typed G R hE i hi) (q4.2.2 ▸ val_typed G R hE w hw)
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => rw [hp] at p4; simp at p4
  | _, [] | _, [_] | _, [_, _] | _, _ :: _ :: _ :: _ :: _ => rw [hq] at q4; simp at q4

/-- What it has at another. -/
theorem miss_val (hE : Fine g In E₀) {u s j x y a i w : Nat} (hu : u < g.rows) (hx : sel x) (hy : sto y)
    (h1 : (g.row u).op = .known x) (h2 : (g.row u).args = [s, j]) (h3 : (g.row s).op = .known y) (h4 : (g.row s).args = [a, i, w])
    {v z : Nat} (hv : v < g.rows) (hz : sel z) (h5 : (g.row v).op = .known z) (h6 : (g.row v).args = [a, j]) (hij : V! i ≠ V! j) :
    V! u = V! v := by
  have hs : s < g.rows := Nat.lt_trans (args_lt G R hu (by simp [h2])) hu
  have hj : j < g.rows := Nat.lt_trans (args_lt G R hu (by simp [h2])) hu
  have ha : a < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  have hi : i < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  have hw : w < g.rows := Nat.lt_trans (args_lt G R hs (by simp [h4])) hs
  obtain ⟨p, p1, p2, p3, p4⟩ := kin G R hu h1
  obtain ⟨q, q1, q2, q3, q4⟩ := kin G R hs h3
  obtain ⟨r, r1, r2, r3, r4⟩ := kin G R hv h5
  rw [h2] at p4
  rw [h4] at q4
  rw [h6] at r4
  match hp : (g.row p).args, hq : (g.row q).args, hr : (g.row r).args with
  | [a₁, j₁], [b, i', w'], [a₂, j₂] =>
    rw [hp] at p4; rw [hq] at q4; rw [hr] at r4
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at p4 q4 r4
    rw [val_name G R hu h1, h2, val_name G R hv h5, h6]
    simp only [List.map_cons, List.map_nil]
    rw [val_name G R hs h3, h4, p3, q3, r3]
    exact A.miss p q r x y z a₁ j₁ b i' w' a₂ j₂ p1 q1 r1 hx hy hz p2 hp q2 hq r2 hr (q3 ▸ p4.1) (q4.1 ▸ r4.1) (p4.2 ▸ r4.2) _ _ _ _
      (q4.1 ▸ val_typed G R hE a ha) (q4.2.1 ▸ val_typed G R hE i hi) (q4.2.2 ▸ val_typed G R hE w hw) (p4.2 ▸ val_typed G R hE j hj) hij
  | [], _, _ | [_], _, _ | _ :: _ :: _ :: _, _, _ => rw [hp] at p4; simp at p4
  | _, [], _ | _, [_], _ | _, [_, _], _ | _, _ :: _ :: _ :: _ :: _, _ => rw [hq] at q4; simp at q4
  | _, _, [] | _, _, [_] | _, _, _ :: _ :: _ :: _ => rw [hr] at r4; simp at r4

theorem given_kind {t : Nat} (_h : t < g.rows) (hg : ¬(t < g.own ∨ g.via t ≠ .given)) : g.own ≤ t ∧ g.via t = .given := by
  refine ⟨Nat.not_lt.mp fun h' => hg (.inl h'), Classical.byContradiction fun h' => hg (.inr h')⟩

theorem eq_val (hE : Fine g In E₀) {t u v : Nat} (h : t < g.rows) (ho : (g.row t).op = .eq) (ha : (g.row t).args = [u, v]) :
    yes (V! t) = true ↔ V! u = V! v := by
  by_cases hg : t < g.own ∨ g.via t ≠ .given
  · rw [val_known G R h (by rw [ho]; trivial) hg, ho, ha]; simp [sem, yes]
  obtain ⟨h1, hv⟩ := given_kind G R A h hg
  rw [val_given G R h1 hv]
  simp only [yes, true_iff]
  rcases G.given t h1 h hv with ⟨_, _, _, hr⟩ | hr
  · rw [hr.is] at ho; simp at ho
  cases hr with
  | hit h2 | miss h2 => rw [h2] at ho; simp at ho
  | one h2 hx hy h3 h4 h5 h6 =>
    rw [h2] at ha
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact one_val G R A hE (Nat.lt_trans (args_lt G R h (by simp [h2])) h) hx hy h3 h4 h5 h6

/-- A row that is given is true by what its operator makes of its arguments. -/
theorem given_val (hE : Fine g In E₀) {t : Nat} (h0 : g.own ≤ t) (h : t < g.rows) (hv : g.via t = .given) :
    sem width f (g.row t).op (g.row t).sort ((g.row t).args.map V!) = .bool true := by
  have lt : ∀ a, a ∈ (g.row t).args → a < g.rows := fun a ha => Nat.lt_trans (args_lt G R h ha) h
  rcases G.given t h0 h hv with ⟨i, l, r, hr⟩ | hr
  · rw [hr.is]; exact congrArg V.bool (good_val G R hE hr h0 h)
  cases hr with
  | one h2 =>
    have := (eq_val G R A hE h (by rw [h2]) (by rw [h2])).mp (by rw [val_given G R h0 hv]; rfl)
    rw [h2]; simp [sem, this]
  | @hit e q u v s j x y a i h1 h2 h3 h4 h5 hx hy h6 h7 h8 h9 =>
    have he := lt e (by simp [h1])
    have hq := lt q (by simp [h1])
    have hu : u < g.rows := Nat.lt_trans (args_lt G R hq (by simp [h5])) hq
    rw [h1]
    simp only [List.map_cons, List.map_nil, sem, V.bool.injEq, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hij : V! i = V! j
    · exact .inr ((eq_val G R A hE hq h4 h5).mpr (hit_val G R A hE hu hx hy h6 h7 h8 h9 hij))
    · exact .inl (Bool.eq_false_iff.mpr fun h => hij ((eq_val G R A hE he h2 h3).mp h))
  | @miss e q u v s j x y z a i w h1 h2 h3 h4 h5 hx hy hz h6 h7 h8 h9 h10 h11 =>
    have he := lt e (by simp [h1])
    have hq := lt q (by simp [h1])
    have hu : u < g.rows := Nat.lt_trans (args_lt G R hq (by simp [h5])) hq
    have hw : v < g.rows := Nat.lt_trans (args_lt G R hq (by simp [h5])) hq
    rw [h1]
    simp only [List.map_cons, List.map_nil, sem, V.bool.injEq, Bool.or_eq_true]
    by_cases hij : V! i = V! j
    · exact .inl ((eq_val G R A hE he h2 h3).mpr hij)
    · exact .inr ((eq_val G R A hE hq h4 h5).mpr (miss_val G R A hE hu hx hy h6 h7 h8 h9 hw hz h10 h11 hij))

/-- What the rows of a grown table stand for is what SMT means by them. -/
theorem grown_meant (hE : Fine g In E₀) : Meant width f g.all V! where
  made t r hr hk := by
    unfold all at hr
    split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr
    rename_i h
    subst hr
    by_cases hg : t < g.own ∨ g.via t ≠ .given
    · exact val_known G R h hk hg
    · obtain ⟨h1, hv⟩ := given_kind G R A h hg
      rw [val_given G R h1 hv, given_val G R A hE h1 h hv]
  sorted t r hr h0 := by
    unfold all at hr
    split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr
    rename_i h
    subst hr
    exact (R.bools _).mp (h0 ▸ val_typed G R hE t h)
  bits t r hr hw := by
    unfold all at hr
    split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr
    rename_i h
    subst hr
    exact R.bits _ _ hw (val_typed G R hE t h)

end

/-- A goal that no world of a grown table refutes with the rows that are given
has a claim that follows from its facts, all by the function's own terms. -/
theorem grown_sound {g : Growth} {width f In ev E₀} {sel sto con : Nat → Prop} (G : g.Grown sel sto con)
    (R : Reads width f In g.table g.sort ev) (A : g.Arrays width f In sel sto con) (hE : Fine g In E₀)
    {facts : List Nat} {ask : Nat} {want : Bool} {claim : Prop}
    (h : ∀ at', World width g.all at' → ¬((∀ x ∈ facts, yes (at' x) = true) ∧
      (∀ t, g.own ≤ t → t < g.rows → g.via t = .given → yes (at' t) = true) ∧ yes (at' ask) = want))
    (own : ∀ x ∈ facts, x < g.own) (asks : ask < g.own) (denied : ¬claim → yes (ev E₀ ask) = want)
    (hf : ∀ x ∈ facts, yes (ev E₀ x) = true) : claim :=
  Classical.byContradiction fun hc => h _ (sem_world (grown_meant G R A hE))
    ⟨fun x hx => by rw [val_own G R (own x hx)]; exact hf x hx,
     fun t h0 _ hv => by rw [val_given G R h0 hv]; rfl,
     by rw [val_own G R asks]; exact denied hc⟩

end Growth

end Pia.Solver
