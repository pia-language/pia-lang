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
3. `divisor_needed`: the remainder by zero is not less than it.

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

theorem divisor_needed : ∃ a c : BitVec 8, (0#8).sle a ∧ (0#8).sle c ∧ ¬ (a.srem c).slt c :=
  ⟨1#8, 0#8, by decide⟩

end Pia.Division
