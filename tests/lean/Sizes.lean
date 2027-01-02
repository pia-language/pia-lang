/-
What pia-check takes the operators on bit vectors to give
(tools/pia-check/Sizes.pia, ADR 0122, amendment 1): from terms that are no less
than 0 and no greater than some numbers, one that is so of another number.

A value is read with its sign, as `smt.bv.cmp` reads it. `ones` is the number
that the rule for `smt.bv.or` takes, and is no less than either of the two and
all ones in binary, which `or` stays under. `wide_needed` is a sum that is
below 0 in a sort with no bits to spare, `sign_needed` a shift of a number below
0, and `one_needed` a quotient by 0, which SMT-LIB takes to be -1 for a dividend
that is not below 0.
-/
namespace Pia.Sizes

/-- x is no less than 0 and no greater than h. -/
def Fits {w : Nat} (x : BitVec w) (h : Nat) : Prop := 0 ≤ x.toInt ∧ x.toInt ≤ h

theorem fits_iff {w : Nat} (x : BitVec w) (h : Nat) : Fits x h ↔ x.msb = false ∧ x.toNat ≤ h := by
  unfold Fits
  cases hm : x.msb
  · rw [BitVec.toInt_eq_toNat_of_msb hm]; simp
  · have := BitVec.toInt_neg_of_msb_true hm
    simp; omega

theorem wider {w : Nat} {x : BitVec w} {h k : Nat} (hx : Fits x h) (hk : h ≤ k) : Fits x k :=
  ⟨hx.1, by have := hx.2; omega⟩

theorem and_left {w : Nat} {x : BitVec w} (y : BitVec w) {h : Nat} (hx : Fits x h) : Fits (x &&& y) h := by
  rw [fits_iff] at *
  refine ⟨by simp [hx.1], ?_⟩
  rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_left hx.2

theorem and_right {w : Nat} (x : BitVec w) {y : BitVec w} {h : Nat} (hy : Fits y h) : Fits (x &&& y) h := by
  rw [BitVec.and_comm]; exact and_left x hy

/-- `ones` in Sizes.pia, which starts at 0 with 64 steps to take. -/
def ones (x m : Nat) : Nat → Nat
  | 0 => if x ≤ m then m else 2 ^ 64 - 1
  | n + 1 => if x ≤ m ∨ 2 ^ 63 - 1 < m then (if x ≤ m then m else 2 ^ 64 - 1) else ones x (2 * m + 1) n

theorem ones_all (x : Nat) (hx : x < 2 ^ 64) : ∀ n m, (∃ k, m + 1 = 2 ^ k) →
    x ≤ ones x m n ∧ ∃ k, ones x m n + 1 = 2 ^ k := by
  have last : ∀ m, (∃ k, m + 1 = 2 ^ k) → x ≤ (if x ≤ m then m else 2 ^ 64 - 1) ∧
      ∃ k, (if x ≤ m then m else 2 ^ 64 - 1) + 1 = 2 ^ k := by
    intro m hm
    split
    · exact ⟨by assumption, hm⟩
    · exact ⟨by omega, 64, by omega⟩
  intro n
  induction n with
  | zero => exact last
  | succ n ih =>
      intro m hm
      unfold ones
      split
      · exact last m hm
      · obtain ⟨k, hk⟩ := hm
        exact ih _ ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

theorem or_ones {w : Nat} {x y : BitVec w} {h k : Nat} (hx : Fits x h) (hy : Fits y k)
    (hh : h < 2 ^ 64) (hk : k < 2 ^ 64) : Fits (x ||| y) (ones (max h k) 0 64) := by
  obtain ⟨hm, j, hj⟩ := ones_all (max h k) (by omega) 64 0 ⟨0, rfl⟩
  rw [fits_iff] at *
  refine ⟨by simp [hx.1, hy.1], ?_⟩
  have : x.toNat ||| y.toNat < 2 ^ j := Nat.or_lt_two_pow (by omega) (by omega)
  rw [BitVec.toNat_or]; omega

theorem shift {w : Nat} {x : BitVec w} (y : BitVec w) {h : Nat} (hx : Fits x h) :
    Fits (x.sshiftRight y.toNat) (h / 2 ^ y.toNat) := by
  rw [fits_iff] at *
  rw [BitVec.sshiftRight_eq_of_msb_false hx.1]
  have ht : (x >>> y.toNat).toNat = x.toNat / 2 ^ y.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, by rw [ht]; exact Nat.div_le_div_right hx.2⟩
  have hl := hx.1
  rw [BitVec.msb_eq_decide] at *
  have := Nat.div_le_self x.toNat (2 ^ y.toNat)
  simp at *; omega

/-- A shift left, where what it gives is of 64 bits and the sort has 68 or more. -/
theorem raise {w : Nat} {x : BitVec w} {h : Nat} (n : Nat) (hw : 68 ≤ w) (hx : Fits x h)
    (hs : h * 2 ^ n < 2 ^ 64) : Fits (x <<< n) (h * 2 ^ n) := by
  rw [fits_iff] at *
  have hle : x.toNat * 2 ^ n ≤ h * 2 ^ n := Nat.mul_le_mul_right _ hx.2
  have h1 : (2 : Nat) ^ 64 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have ht : (x <<< n).toNat = x.toNat * 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [ht]; exact hle⟩
  rw [BitVec.msb_eq_decide, ht]; simp; omega

/-- In a sort with no bits to spare it may wrap. -/
theorem room_needed : ∃ x : BitVec 8, Fits x 100 ∧ ¬ Fits (x <<< 1) 200 :=
  ⟨100#8, by unfold Fits; decide, by unfold Fits; decide⟩

theorem small {w : Nat} {x : BitVec w} {n : Nat} (hx : x.msb = false) (hn : n ≤ x.toNat) :
    (BitVec.ofNat w n).msb = false ∧ (BitVec.ofNat w n).toNat = n := by
  have hl := x.isLt
  have ht : (BitVec.ofNat w n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ht⟩
  rw [BitVec.msb_eq_decide] at *
  rw [ht]; simp at *; omega

theorem quotient {w : Nat} {x y : BitVec w} {h : Nat} (hx : Fits x h) (hy : y.msb = false) :
    Fits (x.sdiv y) (h / y.toNat) := by
  rw [fits_iff] at *
  have : x.sdiv y = x / y := by rw [BitVec.sdiv_eq]; simp [hx.1, hy]
  have ht : (x / y).toNat = x.toNat / y.toNat := BitVec.toNat_udiv
  rw [this]
  refine ⟨?_, by rw [ht]; exact Nat.div_le_div_right hx.2⟩
  have hs := small hx.1 (Nat.div_le_self x.toNat y.toNat)
  rw [← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hs
  exact hs.1

/-- Of a divisor that is greater than 0, all that says is that the quotient is
no greater than the dividend. -/
theorem less {w : Nat} {x y : BitVec w} {h : Nat} (hx : Fits x h) (hy : y.msb = false) (h0 : y ≠ 0) :
    Fits (BitVec.smtSDiv x y) h := by
  have : BitVec.smtSDiv x y = x.sdiv y := by
    rw [BitVec.sdiv_eq]
    unfold BitVec.smtSDiv
    have hu : BitVec.smtUDiv x y = x.udiv y := by unfold BitVec.smtUDiv; simp_all
    simp [((fits_iff x h).1 hx).1, hy, hu]
  rw [this]
  exact wider (quotient hx hy) (Nat.div_le_self _ _)

theorem remainder {w : Nat} {x y : BitVec w} {h k : Nat} (hx : Fits x h) (hy : Fits y k) :
    Fits (x.srem y) h := by
  rw [fits_iff] at *
  have : x.srem y = x % y := by rw [BitVec.srem_eq]; simp [hx.1, hy.1]
  have ht : (x % y).toNat = x.toNat % y.toNat := BitVec.toNat_umod
  rw [this]
  refine ⟨?_, by rw [ht]; exact Nat.le_trans (Nat.mod_le _ _) hx.2⟩
  have hs := small hx.1 (Nat.mod_le x.toNat y.toNat)
  rw [← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hs
  exact hs.1

/-- Of a divisor that is a literal and not 0, also less than it. -/
theorem below {w : Nat} {x y : BitVec w} {h : Nat} (hx : Fits x h) (hy : y.msb = false) (h0 : y.toNat ≠ 0) :
    Fits (x.srem y) (y.toNat - 1) := by
  have hr := remainder hx ((fits_iff y y.toNat).2 ⟨hy, Nat.le_refl _⟩)
  rw [fits_iff] at *
  refine ⟨hr.1, ?_⟩
  have : x.srem y = x % y := by rw [BitVec.srem_eq]; simp [hx.1, hy]
  rw [this, BitVec.toNat_umod]
  have := Nat.mod_lt x.toNat (Nat.pos_of_ne_zero h0)
  omega

/-- Two numbers whose greatest come to less than 2 to the 66, in 68 bits or in
132. -/
theorem total {w : Nat} {x y : BitVec w} {h k : Nat} (hw : 68 ≤ w) (hx : Fits x h) (hy : Fits y k)
    (hh : h + k < 2 ^ 66) : Fits (x + y) (h + k) := by
  rw [fits_iff] at *
  have hp : 2 ^ 67 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have ht : (x + y).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega⟩
  rw [BitVec.msb_eq_decide, ht]; simp; omega

/-- A number that is no less than 0 and has no more than n bits. -/
def Within {w : Nat} (x : BitVec w) (n : Nat) : Prop := n < w ∧ x.toNat < 2 ^ n

/-- Such a number is no less than 0. -/
theorem within_low {w n : Nat} {x : BitVec w} (h : Within x n) : x.msb = false := by
  have hp : 2 ^ n ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by have := h.1; omega)
  have := h.2
  rw [BitVec.msb_eq_decide]; simp; omega

theorem within_of {w h n : Nat} {x : BitVec w} (hx : Fits x h) (hh : h < 2 ^ n) (hn : n < w) : Within x n :=
  ⟨hn, by rw [fits_iff] at hx; omega⟩

/-- A product, whose factors have fewer bits between them than the sort. How great
it is may have no number here, which has 66 bits, but it is no less than 0. -/
theorem product {w a b : Nat} {x y : BitVec w} (hx : Within x a) (hy : Within y b) (h : a + b < w) :
    Within (x * y) (a + b) := by
  have hp : x.toNat * y.toNat < 2 ^ a * 2 ^ b := Nat.mul_lt_mul'' hx.2 hy.2
  rw [← Nat.pow_add] at hp
  have hq : 2 ^ (a + b) < 2 ^ w := Nat.pow_lt_pow_right (by omega) h
  exact ⟨h, by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]; exact hp⟩

/-- A sum has one bit more than the longer of the two. -/
theorem longer {w a b : Nat} {x y : BitVec w} (hx : Within x a) (hy : Within y b) (h : max a b + 1 < w) :
    Within (x + y) (max a b + 1) := by
  have ha : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by omega) (by omega)
  have hq : 2 ^ (max a b + 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) h
  have h1 := hx.2; have h2 := hy.2
  rw [Nat.pow_succ] at hq
  refine ⟨h, ?_⟩
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.pow_succ]; omega

/-- In fewer bits it may wrap. -/
theorem room_for_product : ∃ x y : BitVec 68, Fits x (2 ^ 63) ∧ Fits y 16 ∧ (x * y).msb = true :=
  ⟨BitVec.ofNat 68 (2 ^ 63), 16#68, by unfold Fits; decide, by unfold Fits; decide, by decide⟩

theorem wide_needed : ∃ x y : BitVec 8, Fits x 100 ∧ Fits y 100 ∧ ¬ Fits (x + y) 200 :=
  ⟨100#8, 100#8, by unfold Fits; decide, by unfold Fits; decide, by unfold Fits; decide⟩

theorem sign_needed : ∃ x : BitVec 8, x.toInt ≤ 1 ∧ ¬ Fits (x.sshiftRight 1) 1 :=
  ⟨-1#8, by decide, by unfold Fits; decide⟩

/-- `smt.bv.sdiv` by 0, for a dividend that is not below 0. -/
theorem one_needed : ∃ x : BitVec 8, Fits x 1 ∧ ¬ Fits (BitVec.smtSDiv x 0#8) 1 :=
  ⟨1#8, by unfold Fits; decide, by unfold Fits; decide⟩

end Pia.Sizes
