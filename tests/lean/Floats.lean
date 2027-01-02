/-
The order of floats by their bits, as pia-check reads it (tools/pia-check/Floats.pia).

A float of w bits is a sign, an exponent of w - 1 - p bits and p bits of a fraction.
`worth` is what one without its sign stands for, as a multiple of the least number
above 0: the fraction alone where the exponent is 0, and else the fraction with the bit
that is not written, moved up by the exponent less 1. Infinity, whose exponent is the
greatest, then comes out one step past the greatest number, so it is above each.
`order_sound`: the keys of two floats that are numbers are in the order of what the
floats stand for, and are equal exactly where those are, as both zeros are.
`fits_sound`: a float between the two literals of `past_low` and `past_top` is, cut to a
whole number, in the machine type that they are for.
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

/-- A float is a multiple m of the least number above 0, of which u make 1. Above the
number 1 below lo, or from lo on, it is cut to lo or more, and below the one 1 above hi
to hi or less. -/
theorem fits_sound (m u lo hi : Int) (hu : 0 < u) (h0 : lo ≤ 0) (h1 : 0 ≤ hi)
    (a : (lo - 1) * u < m ∨ lo * u ≤ m) (b : m < (hi + 1) * u) :
    lo ≤ m.tdiv u ∧ m.tdiv u ≤ hi := by
  have hl : (lo - 1) * u < m := by
    rcases a with a | a
    · exact a
    · have : (lo - 1) * u = lo * u - u := by rw [Int.sub_mul, Int.one_mul]
      omega
  by_cases h : 0 ≤ m
  · rw [Int.tdiv_eq_ediv_of_nonneg h]
    have l := Int.ediv_nonneg h (Int.le_of_lt hu)
    have g := Int.ediv_lt_of_lt_mul hu b
    omega
  · have e : m.tdiv u = -((-m) / u) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -m), Int.neg_tdiv, Int.neg_neg]
    have l := Int.ediv_nonneg (by omega : 0 ≤ -m) (Int.le_of_lt hu)
    have g : (-m) / u < 1 - lo := Int.ediv_lt_of_lt_mul hu (by
      have : (1 - lo) * u = -((lo - 1) * u) := by rw [← Int.neg_mul]; congr 1; omega
      omega)
    omega

/-- Without the bounds it would not be: one at the number 1 below lo is cut to that. -/
theorem fits_needed : ¬ (-128 ≤ (-129 * 8 : Int).tdiv 8) := by decide

/-- The literals of `past_top`, and those of `past_low`, whose bits are 2^32 or 2^64 more
than the number below 0 that piac writes, so that without the sign this is left. -/
theorem tops_32 :
    worth 23 1124073472 = 2 ^ 7 * 2 ^ 149 ∧
    worth 23 1132462080 = 2 ^ 8 * 2 ^ 149 ∧
    worth 23 1191182336 = 2 ^ 15 * 2 ^ 149 ∧
    worth 23 1199570944 = 2 ^ 16 * 2 ^ 149 ∧
    worth 23 1325400064 = 2 ^ 31 * 2 ^ 149 ∧
    worth 23 1333788672 = 2 ^ 32 * 2 ^ 149 ∧
    worth 23 1593835520 = 2 ^ 63 * 2 ^ 149 ∧
    worth 23 1602224128 = 2 ^ 64 * 2 ^ 149 := by decide +kernel
theorem tops_64 :
    worth 52 4638707616191610880 = 2 ^ 7 * 2 ^ 1074 ∧
    worth 52 4643211215818981376 = 2 ^ 8 * 2 ^ 1074 ∧
    worth 52 4674736413210574848 = 2 ^ 15 * 2 ^ 1074 ∧
    worth 52 4679240012837945344 = 2 ^ 16 * 2 ^ 1074 ∧
    worth 52 4746794007248502784 = 2 ^ 31 * 2 ^ 1074 ∧
    worth 52 4751297606875873280 = 2 ^ 32 * 2 ^ 1074 ∧
    worth 52 4890909195324358656 = 2 ^ 63 * 2 ^ 1074 ∧
    worth 52 4895412794951729152 = 2 ^ 64 * 2 ^ 1074 := by decide +kernel
theorem lows_32 :
    worth 23 (2 ^ 31 - 1082130432) = 1 * 2 ^ 149 ∧
    worth 23 (2 ^ 31 - 1023344640) = 129 * 2 ^ 149 ∧
    worth 23 (2 ^ 31 - 956301056) = 32769 * 2 ^ 149 ∧
    worth 23 (2 ^ 31 - 822083584) = 2 ^ 31 * 2 ^ 149 ∧
    worth 23 (2 ^ 31 - 553648128) = 2 ^ 63 * 2 ^ 149 := by decide +kernel
theorem lows_64 :
    worth 52 (2 ^ 63 - 4616189618054758400) = 1 * 2 ^ 1074 ∧
    worth 52 (2 ^ 63 - 4584629236291076096) = 129 * 2 ^ 1074 ∧
    worth 52 (2 ^ 63 - 4548635486205247488) = 32769 * 2 ^ 1074 ∧
    worth 52 (2 ^ 63 - 4476578029604175872) = 2147483649 * 2 ^ 1074 ∧
    worth 52 (2 ^ 63 - 4332462841530417152) = 2 ^ 63 * 2 ^ 1074 := by decide +kernel

end Pia.Floats
