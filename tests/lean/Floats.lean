/-
The order of floats by their bits, as pia-check reads it (tools/pia-check/Floats.pia).

A float of w bits is a sign, an exponent of w - 1 - p bits and p bits of a fraction.
`worth` is what one without its sign stands for, as a multiple of the least number
above 0: the fraction alone where the exponent is 0, and else the fraction with the bit
that is not written, moved up by the exponent less 1. Infinity, whose exponent is the
greatest, then comes out one step past the greatest number, so it is above each.
`order_sound`: the keys of two floats that are numbers are in the order of what the
floats stand for, and are equal exactly where those are, as both zeros are.
-/

namespace Pia.Floats

def worth (p n : Nat) : Nat :=
  if n / 2 ^ p = 0 then n else (2 ^ p + n % 2 ^ p) * 2 ^ (n / 2 ^ p - 1)

theorem worth_step (p n : Nat) : worth p n < worth p (n + 1) := by
  have hp : 0 < 2 ^ p := Nat.two_pow_pos p
  have hd := Nat.div_add_mod n (2 ^ p)
  have hm := Nat.mod_lt n hp
  unfold worth
  by_cases h : n % 2 ^ p + 1 = 2 ^ p
  · -- The fraction is full: the exponent goes up by one.
    have hn : n + 1 = 2 ^ p * (n / 2 ^ p + 1) := by rw [Nat.mul_add]; omega
    have hq : (n + 1) / 2 ^ p = n / 2 ^ p + 1 := by rw [hn, Nat.mul_div_cancel_left _ hp]
    have hr : (n + 1) % 2 ^ p = 0 := by rw [hn, Nat.mul_mod_right]
    rw [hq, hr, ite_eq_right (Nat.succ_ne_zero _)]
    by_cases h0 : n / 2 ^ p = 0
    · rw [ite_eq_left h0, h0]
      rw [h0] at hd
      simp
      omega
    · rw [ite_eq_right h0]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.pow_succ,
        Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have hn : n + 1 = (n % 2 ^ p + 1) + 2 ^ p * (n / 2 ^ p) := by omega
    have hl : n % 2 ^ p + 1 < 2 ^ p := by omega
    have hq : (n + 1) / 2 ^ p = n / 2 ^ p := by
      rw [hn, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]
    have hr : (n + 1) % 2 ^ p = n % 2 ^ p + 1 := by
      rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    rw [hq, hr]
    split
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem worth_lt {p m n : Nat} (h : m < n) : worth p m < worth p n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact Nat.lt_trans (ih h) (worth_step p k)
    · exact h ▸ worth_step p m

theorem worth_zero (p : Nat) : worth p 0 = 0 := by simp [worth]

/-- What the float with the sign s and the other bits n stands for. -/
def stands (p : Nat) (s : Bool) (n : Nat) : Int := if s then -(worth p n : Int) else worth p n

/-- Its key, as a number. -/
def key (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n

theorem order_sound (p : Nat) (s t : Bool) (m n : Nat) :
    key s m < key t n ↔ stands p s m < stands p t n := by
  have z := worth_zero p
  have a : m < n → worth p m < worth p n := worth_lt
  have b : n < m → worth p n < worth p m := worth_lt
  have c : 0 < m → worth p 0 < worth p m := worth_lt
  have d : 0 < n → worth p 0 < worth p n := worth_lt
  have e : m = n → worth p m = worth p n := fun h => h ▸ rfl
  have f : m = 0 → worth p m = 0 := fun h => h ▸ z
  have g : n = 0 → worth p n = 0 := fun h => h ▸ z
  cases s <;> cases t <;> simp only [key, stands, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- Two keys are equal where the floats stand for one number. -/
theorem same_sound (p : Nat) (s t : Bool) (m n : Nat) :
    key s m = key t n ↔ stands p s m = stands p t n := by
  have h := order_sound p s t m n
  have k := order_sound p t s n m
  omega

/-- The key as the terms work it out, on the machine's numbers of w + 1 bits: the
signed number that it is there is the key, as it is too near 0 to wrap. -/
theorem key_term {w : Nat} (x : BitVec (w + 1)) :
    (if 2 ^ w ≤ x.toNat then -(BitVec.ofNat (w + 1) (x.toNat % 2 ^ w))
      else BitVec.ofNat (w + 1) (x.toNat % 2 ^ w)).toInt =
    key (decide (2 ^ w ≤ x.toNat)) (x.toNat % 2 ^ w) := by
  have hw : 0 < 2 ^ w := Nat.two_pow_pos w
  have hm := Nat.mod_lt x.toNat hw
  have hs : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  have hl : x.toNat % 2 ^ w < 2 ^ (w + 1) := by omega
  generalize x.toNat % 2 ^ w = m at *
  have hb : (BitVec.ofNat (w + 1) m).toNat = m := by simp [Nat.mod_eq_of_lt hl]
  by_cases h : 2 ^ w ≤ x.toNat
  · simp only [h, ite_true, decide_true, key]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, hb]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      split <;> omega
  · simp only [h, ite_false, decide_false, key, Bool.false_eq_true]
    rw [BitVec.toInt_eq_toNat_cond, hb]
    split <;> omega

/-- To clear the sign is to take the rest of a division. -/
theorem bare_term {w : Nat} (x : BitVec (w + 1)) :
    (x &&& BitVec.ofNat (w + 1) (2 ^ w - 1)).toNat = x.toNat % 2 ^ w := by
  have hw : 0 < 2 ^ w := Nat.two_pow_pos w
  have hs : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- The literals: infinity has the greatest exponent and no fraction, and 1 is 2 to the
149 of the least numbers above 0 of 32 bits. -/
theorem infinity_32 : 2139095040 = (2 ^ 8 - 1) * 2 ^ 23 := by decide
theorem infinity_64 : 9218868437227405312 = (2 ^ 11 - 1) * 2 ^ 52 := by decide
theorem one_32 : worth 23 1065353216 = 2 ^ 149 := by decide

/-- To compare the bits alone is not enough: -2 is below -1, and its bits above. -/
theorem key_needed : stands 23 true 1073741824 < stands 23 true 1065353216 ∧
    ¬ (BitVec.ofNat 32 (2 ^ 31 + 1073741824)).slt (BitVec.ofNat 32 (2 ^ 31 + 1065353216)) := by decide

end Pia.Floats
