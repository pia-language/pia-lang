/-
Between which two numbers pia-check takes the operators on bit vectors to give
one (tools/pia-check/Spans.pia, ADR 0122, amendment 1), of operands that are
each between two, none of them below 0.

A value is read with its sign, as `smt.bv.cmp` reads it. `least_needed` is a
difference of two numbers that are both in range and that is below 0, which is
why `taken` asks that the most that is taken is no more than the least that it
is taken from; `room_needed` a product in a sort with no bits to spare.
-/
namespace Pia.Spans

/-- x is no less than a and no greater than b, and so not below 0. -/
def Btw {w : Nat} (x : BitVec w) (a b : Nat) : Prop := (a : Int) ≤ x.toInt ∧ x.toInt ≤ b

theorem btw_iff {w : Nat} (x : BitVec w) (a b : Nat) :
    Btw x a b ↔ x.msb = false ∧ a ≤ x.toNat ∧ x.toNat ≤ b := by
  unfold Btw
  cases hm : x.msb
  · rw [BitVec.toInt_eq_toNat_of_msb hm]; simp
  · have := BitVec.toInt_neg_of_msb_true hm
    simp; omega

/-- A number of less than 2 to the 67 is not below 0 in 68 bits or more. -/
theorem room {w : Nat} {x : BitVec w} (hw : 68 ≤ w) (hx : x.toNat < 2 ^ 67) : x.msb = false := by
  have hp : 2 ^ 67 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [BitVec.msb_eq_decide]; simp; omega

theorem whole {w : Nat} (hw : 68 ≤ w) : 2 ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw

/-- `joined`: either of two. -/
theorem wider {w : Nat} {x : BitVec w} {a b a' b' : Nat} (hx : Btw x a b) (ha : a' ≤ a) (hb : b ≤ b') : Btw x a' b' :=
  ⟨by have := hx.1; omega, by have := hx.2; omega⟩

theorem added {w : Nat} {x y : BitVec w} {a b c d : Nat} (hw : 68 ≤ w) (hx : Btw x a b) (hy : Btw y c d)
    (hh : b + d < 2 ^ 66) : Btw (x + y) (a + c) (b + d) := by
  rw [btw_iff] at *
  have hq := whole hw
  have ht : (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨room hw (by omega), by omega, by omega⟩

/-- piac writes it as `smt.bv.add` of one and `smt.bv.neg` of the other. -/
theorem taken {w : Nat} {x y : BitVec w} {a b c d : Nat} (hw : 68 ≤ w) (hx : Btw x a b) (hy : Btw y c d)
    (hb : b < 2 ^ 64) (hd : d ≤ a) : Btw (x + -y) (a - d) (b - c) := by
  rw [btw_iff] at *
  have hq := whole hw
  have ht : (x + -y).toNat = x.toNat - y.toNat := by
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  exact ⟨room hw (by omega), by omega, by omega⟩

theorem times {w : Nat} {x y : BitVec w} {a b c d : Nat} (hw : 68 ≤ w) (hx : Btw x a b) (hy : Btw y c d)
    (hb : b < 2 ^ 32) (hd : d < 2 ^ 32) : Btw (x * y) (a * c) (b * d) := by
  rw [btw_iff] at *
  have hq := whole hw
  have hl : a * c ≤ x.toNat * y.toNat := Nat.mul_le_mul hx.2.1 hy.2.1
  have hh : x.toNat * y.toNat ≤ b * d := Nat.mul_le_mul hx.2.2 hy.2.2
  have hm : b * d ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  have ht : (x * y).toNat = x.toNat * y.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨room hw (by omega), by omega, by omega⟩

/-- By a number that is greater than 0. -/
theorem divided {w : Nat} {x y : BitVec w} {a b c d : Nat} (hw : 68 ≤ w) (hx : Btw x a b) (hy : Btw y c d)
    (hb : b < 2 ^ 64) (hc : 0 < c) : Btw (BitVec.smtSDiv x y) 0 (b / c) := by
  rw [btw_iff] at *
  have h0 : y ≠ 0#w := by intro h; rw [h] at hy; simp at hy; omega
  have hs : BitVec.smtSDiv x y = x / y := by
    unfold BitVec.smtSDiv BitVec.smtUDiv
    simp [hx.1, hy.1, h0]
  have ht : (x / y).toNat = x.toNat / y.toNat := BitVec.toNat_udiv
  have h1 : x.toNat / y.toNat ≤ b / c :=
    Nat.le_trans (Nat.div_le_div_right hx.2.2) (Nat.div_le_div_left hy.2.1 hc)
  have h2 : b / c ≤ b := Nat.div_le_self _ _
  rw [hs]
  exact ⟨room hw (by omega), by omega, by omega⟩

theorem remains {w : Nat} {x y : BitVec w} {a b c d : Nat} (hw : 68 ≤ w) (hx : Btw x a b) (hy : Btw y c d)
    (hd : d < 2 ^ 64) (hc : 0 < c) : Btw (x.srem y) 0 (min b (d - 1)) := by
  rw [btw_iff] at *
  have hs : x.srem y = x % y := by rw [BitVec.srem_eq]; simp [hx.1, hy.1]
  have ht : (x % y).toNat = x.toNat % y.toNat := BitVec.toNat_umod
  have h1 := Nat.mod_lt x.toNat (show 0 < y.toNat by omega)
  have h2 := Nat.mod_le x.toNat y.toNat
  rw [hs]
  exact ⟨room hw (by omega), by omega, by omega⟩

theorem least_needed : ∃ x y : BitVec 68, Btw x 0 9 ∧ Btw y 0 5 ∧ ¬ Btw (x + -y) 0 9 :=
  ⟨0#68, 5#68, by unfold Btw; decide, by unfold Btw; decide, by unfold Btw; decide⟩

theorem room_needed : ∃ x y : BitVec 8, Btw x 0 20 ∧ Btw y 0 20 ∧ ¬ Btw (x * y) 0 400 :=
  ⟨16#8, 8#8, by unfold Btw; decide, by unfold Btw; decide, by unfold Btw; decide⟩

end Pia.Spans
