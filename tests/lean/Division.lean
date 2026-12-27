/-
What a division gives (ADR 0122, amendment 1). piac proves a goal that divides
from facts about the quotient and the remainder, since a solver that works bit
by bit does not find them. A core file states them once at each width, over
constants for the two operands (`runDivision` in src/verify/Arithmetic.cpp),
and tools/pia-check/Meaning.pia holds each one that a goal assumes to that.
This file proves them of the bit-vectors they are said of, at any width:

1. `rebuilds`: the quotient times the divisor, and the remainder, make the
   dividend, whatever the signs.
2. `quotient_sound` and `remainder_sound`: of two operands that are not
   negative, and a divisor that is not zero, the quotient is between zero and
   the dividend, and the remainder is too and is less than the divisor.
   `positive_sound`: so it is of a divisor that is more than zero.
3. `signed_quotient_sound` and `signed_remainder_sound`: what is said of any
   operands, by their signs, but for a dividend, or a divisor, that is the
   least value there is: it has no negation.
4. `divisor_needed` and `least_needed`: the remainder by zero is not less than
   it, and the quotient of the least value may be out of its range.

What it takes as given: that `smt.bv.sdiv` and `smt.bv.srem` are Lean's `sdiv`
and `srem` where the divisor is not zero, and that `smt.bv.cmp` compares as
signed for its first four kinds.
-/
namespace Pia.Division

variable {w : Nat}

/-- A number that is not negative is one whose sign bit is not set. -/
theorem msb_of {a : BitVec w} (h : (0#w).sle a) : a.msb = false := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at h
  cases hm : a.msb with
  | false => rfl
  | true => have := BitVec.toInt_neg_of_msb_true hm; omega

theorem rebuilds (a c : BitVec w) : a.sdiv c * c + a.srem c = a := by
  have key : ∀ x y : BitVec w, x / y * y + x % y = x := fun x y => by
    rw [BitVec.mul_comm, BitVec.add_comm]
    apply BitVec.eq_of_toNat_eq
    have h := Nat.mod_add_div x.toNat y.toNat
    have hx := x.isLt
    have : y.toNat * (x.toNat / y.toNat) < 2 ^ w := by omega
    rw [BitVec.toNat_add, BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_udiv,
      Nat.mod_eq_of_lt this, h, Nat.mod_eq_of_lt hx]
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases a.msb <;> cases c.msb <;> simp only [BitVec.udiv_eq]
  · exact key a c
  · rw [BitVec.neg_mul, ← BitVec.mul_neg]; exact key a (-c)
  · rw [BitVec.neg_mul, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add, key, BitVec.neg_neg]
  · have h := key (-a) (-c)
    rw [BitVec.mul_neg] at h
    have h' := congrArg (- ·) h
    simpa only [BitVec.neg_add, BitVec.neg_neg, BitVec.sub_eq_add_neg] using h'

theorem quotient_sound (a c : BitVec w) (ha : (0#w).sle a) (hc : (0#w).sle c) (_ : c ≠ 0#w) :
    a.sdiv c * c + a.srem c = a ∧ (0#w).sle (a.sdiv c) ∧ (a.sdiv c).sle a := by
  refine ⟨rebuilds a c, ?_⟩
  have ma := msb_of ha
  have mc := msb_of hc
  have hq : a.sdiv c = a / c := by rw [BitVec.sdiv_eq, ma, mc]; rfl
  have mq : (a / c).msb = false := BitVec.msb_udiv_eq_false_of ma
  have hle := Nat.div_le_self a.toNat c.toNat
  rw [hq]
  simp only [BitVec.sle_eq_decide, decide_eq_true_eq, BitVec.toInt_zero,
    BitVec.toInt_eq_toNat_of_msb mq, BitVec.toInt_eq_toNat_of_msb ma, BitVec.toNat_udiv]
  generalize a.toNat / c.toNat = q at *
  omega

theorem remainder_sound (a c : BitVec w) (ha : (0#w).sle a) (hc : (0#w).sle c) (h0 : c ≠ 0#w) :
    a.sdiv c * c + a.srem c = a ∧ ((0#w).sle (a.srem c) ∧ (a.srem c).sle a) ∧ (a.srem c).slt c := by
  refine ⟨rebuilds a c, ?_⟩
  have ma := msb_of ha
  have mc := msb_of hc
  have hr : a.srem c = a % c := by rw [BitVec.srem_eq, ma, mc]
  have mr : (a % c).msb = false := BitVec.msb_umod_eq_false_of_left ma c
  have hle := Nat.mod_le a.toNat c.toNat
  have hpos : 0 < c.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hlt := Nat.mod_lt a.toNat hpos
  rw [hr]
  simp only [BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero,
    BitVec.toInt_eq_toNat_of_msb mr, BitVec.toInt_eq_toNat_of_msb ma,
    BitVec.toInt_eq_toNat_of_msb mc, BitVec.toNat_umod]
  generalize a.toNat % c.toNat = m at *
  omega

/-- The same of a divisor that is more than zero, and so is not. -/
theorem positive_sound (a c : BitVec w) (ha : (0#w).sle a) (hc : (0#w).slt c) :
    ((0#w).sle (a.sdiv c) ∧ (a.sdiv c).sle a) ∧
    ((0#w).sle (a.srem c) ∧ (a.srem c).sle a) ∧ (a.srem c).slt c := by
  have h0 : c ≠ 0#w := by rintro rfl; simp [BitVec.slt_eq_decide] at hc
  have hc' : (0#w).sle c := by
    simp only [BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq] at *; omega
  exact ⟨(quotient_sound a c ha hc' h0).2, (remainder_sound a c ha hc' h0).2⟩

/-- The quotient of two integers, rounded towards zero, is between zero and the
dividend or its negation, and strictly so for a divisor that is not 1 or -1. -/
theorem quotient_range (x y : Int) (h0 : y ≠ 0) :
    (0 ≤ x ∧ 0 < y → 0 ≤ x.tdiv y ∧ x.tdiv y ≤ x) ∧
    (x ≤ 0 ∧ 0 < y → x ≤ x.tdiv y ∧ x.tdiv y ≤ 0) ∧
    (0 ≤ x ∧ y < 0 → -x ≤ x.tdiv y ∧ x.tdiv y ≤ 0) ∧
    (x ≤ 0 ∧ y < 0 → 0 ≤ x.tdiv y ∧ x.tdiv y ≤ -x) ∧
    (y = 1 → x.tdiv y = x) ∧ (y = -1 → x.tdiv y = -x) ∧
    ((¬ y = 1 ∧ ¬ y = -1) ∧ 0 < x → -x < x.tdiv y ∧ x.tdiv y < x) ∧
    ((¬ y = 1 ∧ ¬ y = -1) ∧ x < 0 → x < x.tdiv y ∧ x.tdiv y < -x) := by
  have pos : ∀ m n : Nat, 0 < n → ((m / n : Nat) : Int) ≤ m ∧ (n ≠ 1 → 0 < m → ((m / n : Nat) : Int) < m) := by
    intro m n hn
    refine ⟨by exact_mod_cast Nat.div_le_self m n, fun h1 hm => ?_⟩
    exact_mod_cast Nat.div_lt_self hm (by omega)
  obtain ⟨m, rfl | rfl⟩ := x.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := y.eq_nat_or_neg <;>
    have hp := pos m n (by omega) <;>
    simp only [Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, ← Int.ofNat_tdiv] <;>
    have h1 : n = 1 → m / n = m := (by rintro rfl; exact Nat.div_one m) <;>
    generalize m / n = q at * <;> omega

theorem remainder_range (x y : Int) :
    (0 < y → -y < x.tmod y ∧ x.tmod y < y) ∧ (y < 0 → y < x.tmod y ∧ x.tmod y < -y) ∧
    (0 ≤ x → 0 ≤ x.tmod y) ∧ (x ≤ 0 → x.tmod y ≤ 0) := by
  obtain ⟨m, rfl | rfl⟩ := x.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := y.eq_nat_or_neg <;>
    have hlt : 0 < n → m % n < n := Nat.mod_lt m <;>
    simp only [Int.neg_tmod, Int.tmod_neg, ← Int.ofNat_tmod] <;>
    have h0 : m = 0 → m % n = 0 := (by rintro rfl; exact Nat.zero_mod n) <;>
    generalize m % n = r at * <;> omega

/-- The least value but one is no greater than a: a has a negation. -/
theorem toInt_neg_of {a : BitVec w} (h : a ≠ BitVec.intMin w) : (0#w - a).toInt = - a.toInt := by
  rw [BitVec.zero_sub, BitVec.toInt_neg_of_ne_intMin h]

theorem not_least (hw : 1 < w) {a : BitVec w} (h : (BitVec.intMin w + 1#w).sle a) :
    a ≠ BitVec.intMin w := by
  rintro rfl
  rw [BitVec.sle_eq_decide, decide_eq_true_eq] at h
  have hp : (2 : Int) ≤ 2 ^ (w - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have h2 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega]
    rw [Int.pow_succ]; omega
  rw [BitVec.toInt_add, BitVec.toInt_intMin_of_pos (by omega), BitVec.toInt_one hw] at h
  rw [Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)] at h
  omega

/-- What `signedQuotient` states. -/
theorem signed_quotient_sound (hw : 1 < w) (a c : BitVec w) (ha : (BitVec.intMin w + 1#w).sle a)
    (h0 : c ≠ 0#w) :
    let q := a.sdiv c
    let n := 0#w - a
    q * c + a.srem c = a ∧
    ((0#w).sle a ∧ (0#w).slt c → (0#w).sle q ∧ q.sle a) ∧
    (a.sle 0#w ∧ (0#w).slt c → a.sle q ∧ q.sle 0#w) ∧
    ((0#w).sle a ∧ c.slt 0#w → n.sle q ∧ q.sle 0#w) ∧
    (a.sle 0#w ∧ c.slt 0#w → (0#w).sle q ∧ q.sle n) ∧
    (c = 1#w → q = a) ∧ (c = -1#w → q = n) ∧
    ((c ≠ 1#w ∧ c ≠ -1#w) ∧ (0#w).slt a → n.slt q ∧ q.slt a) ∧
    ((c ≠ 1#w ∧ c ≠ -1#w) ∧ a.slt 0#w → a.slt q ∧ q.slt n) := by
  intro q n
  have hm := not_least hw ha
  have hn : n.toInt = - a.toInt := toInt_neg_of hm
  have hq : q.toInt = a.toInt.tdiv c.toInt := BitVec.toInt_sdiv_of_ne_or_ne a c (.inl hm)
  have c0 : c.toInt ≠ 0 := fun h => h0 (BitVec.eq_of_toInt_eq (by simpa using h))
  have one : (1#w).toInt = 1 := BitVec.toInt_one hw
  have neg : (-1#w).toInt = -1 := by
    rw [BitVec.toInt_neg_of_ne_intMin, one]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_intMin, BitVec.toNat_one (by omega)] at this
    have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt this] at *
    omega
  have i1 : c = 1#w ↔ c.toInt = 1 := by rw [← BitVec.toInt_inj, one]
  have i2 : c = -1#w ↔ c.toInt = -1 := by rw [← BitVec.toInt_inj, neg]
  refine ⟨rebuilds a c, ?_⟩
  simp only [BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero,
    ne_eq, i1, i2, ← BitVec.toInt_inj (y := a), ← BitVec.toInt_inj (y := n), hn, hq]
  generalize a.toInt = x at *
  generalize c.toInt = y at *
  exact quotient_range x y c0

/-- What `signedRemainder` states. -/
theorem signed_remainder_sound (hw : 1 < w) (a c : BitVec w) (hc : (BitVec.intMin w + 1#w).sle c)
    (_ : c ≠ 0#w) :
    let m := a.srem c
    let n := 0#w - c
    a.sdiv c * c + m = a ∧
    ((0#w).slt c → n.slt m ∧ m.slt c) ∧ (c.slt 0#w → c.slt m ∧ m.slt n) ∧
    ((0#w).sle a → (0#w).sle m) ∧ (a.sle 0#w → m.sle 0#w) := by
  intro m n
  have hn : n.toInt = - c.toInt := toInt_neg_of (not_least hw hc)
  have hm : m.toInt = a.toInt.tmod c.toInt := BitVec.toInt_srem a c
  refine ⟨rebuilds a c, ?_⟩
  simp only [BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero, hn, hm]
  generalize a.toInt = x at *
  generalize c.toInt = y at *
  exact remainder_range x y

/-- The least value is its own negation, so what is said of the quotient is not
so of it. -/
theorem least_needed : ∃ a c : BitVec 8, c ≠ 0#8 ∧ a.sle 0#8 ∧ c.slt 0#8 ∧
    ¬ (a.sdiv c).sle (0#8 - a) :=
  ⟨128#8, 254#8, by decide⟩

theorem divisor_needed : ∃ a c : BitVec 8, (0#8).sle a ∧ (0#8).sle c ∧ ¬ (a.srem c).slt c :=
  ⟨1#8, 0#8, by decide⟩

end Pia.Division
