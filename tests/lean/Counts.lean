/-
What `clz`, `ctz` and `popcount` are in a goal (Values.pia in tools/pia-check,
ADR 0122, amendment 1).

piac writes the first two as a ladder of tests of one bit each, and the third as
sums of pairs of bits, of fours and of bytes, with no carry from one into the
next. `ladder_right` and `rung_right` say that the first is how many places there
are before the first bit that is 1, and `summed_right` that the other is how many
bits are 1, for a number of 8, 16, 32 or 64 bits in a term of 68 or more.
-/
namespace Pia.Counts

/-- How many of the lowest n bits of m are 1. -/
def ones : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + ones n (m / 2)

theorem ones_none (m : Nat) : ones 0 m = 0 := rfl

theorem ones_add (a b m : Nat) : ones (a + b) m = ones a m + ones b (m / 2 ^ a) := by
  induction a generalizing m with
  | zero => simp [ones]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [ones, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']
    omega

theorem ones_low (n h b : Nat) : ones n (2 ^ n * h + b) = ones n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [ones]
    rw [Nat.pow_succ', Nat.mul_assoc]
    generalize hk : 2 ^ n * h = k at ih ⊢
    rw [show (2 * k + b) % 2 = b % 2 by omega, show (2 * k + b) / 2 = k + b / 2 by omega, ih]

/-- The byte c, k times. -/
def every (c : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 256 * every c k + c

theorem and_bytes (h b m c : Nat) (hb : b < 256) (hc : c < 256) :
    (256 * h + b) &&& (256 * m + c) = 256 * (h &&& m) + (b &&& c) := by
  have hbc : b &&& c < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hb
  have hd := @Nat.and_div_two_pow (256 * h + b) (256 * m + c) 8
  have hm := @Nat.and_mod_two_pow (256 * h + b) (256 * m + c) 8
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at hd hm
  rw [show (256 * h + b) / 256 = h by omega, show (256 * m + c) / 256 = m by omega] at hd
  rw [show (256 * h + b) % 256 = b by omega, show (256 * m + c) % 256 = c by omega] at hm
  omega

def twos (k x : Nat) : Nat := x - (x / 2 &&& every 85 k)
def fours (k v : Nat) : Nat := (v &&& every 51 k) + (v / 4 &&& every 51 k)
def eights (k v : Nat) : Nat := (v + v / 16) &&& every 15 k

theorem low_half : ∀ b < 256, ∀ h < 2, ((h * 128 + b / 2) &&& 85) = (b / 2 &&& 85) := by decide +kernel
theorem low_quarter : ∀ b < 256, ∀ h < 4, ((h * 64 + b / 4) &&& 51) = (b / 4 &&& 51) := by decide +kernel

theorem twos_step (k h b : Nat) (hb : b < 256) : twos (k + 1) (256 * h + b) = 256 * twos k h + (b - (b / 2 &&& 85)) := by
  unfold twos
  rw [show (256 * h + b) / 2 = 256 * (h / 2) + (h % 2 * 128 + b / 2) by omega, every,
    and_bytes _ _ _ _ (by omega) (by decide), low_half b hb (h % 2) (by omega)]
  have h1 : h / 2 &&& every 85 k ≤ h / 2 := Nat.and_le_left
  have h2 : b / 2 &&& 85 ≤ b / 2 := Nat.and_le_left
  omega

theorem fours_step (k h b : Nat) (hb : b < 256) : fours (k + 1) (256 * h + b) = 256 * fours k h + ((b &&& 51) + (b / 4 &&& 51)) := by
  unfold fours
  rw [show (256 * h + b) / 4 = 256 * (h / 4) + (h % 4 * 64 + b / 4) by omega, every,
    and_bytes h b _ _ hb (by decide), and_bytes (h / 4) _ _ _ (by omega) (by decide), low_quarter b hb (h % 4) (by omega)]
  omega

/-- No count of four bits runs over into the next. -/
theorem fours_nibble (k v : Nat) : fours k v % 16 ≤ 6 := by
  have hm : every 51 k % 16 ≤ 3 := by cases k with | zero => decide | succ k => simp only [every]; omega
  have h (x : Nat) : (x &&& every 51 k) % 16 ≤ 3 := by
    rw [show 16 = 2 ^ 4 from rfl, Nat.and_mod_two_pow]
    exact Nat.le_trans Nat.and_le_right hm
  have h1 := h v
  have h2 := h (v / 4)
  unfold fours; omega

theorem and_fifteen (a : Nat) : a &&& 15 = a % 16 := Nat.and_two_pow_sub_one_eq_mod a 4

theorem eights_step (k h b : Nat) (hb : b ≤ 102) (hh : h % 16 ≤ 6) :
    eights (k + 1) (256 * h + b) = 256 * eights k h + (b + b / 16) % 16 := by
  unfold eights
  rw [show 256 * h + b + (256 * h + b) / 16 = 256 * (h + h / 16) + (b + (h % 16 * 16 + b / 16)) by omega, every,
    and_bytes _ _ _ _ (by omega) (by decide), and_fifteen]
  omega

theorem byte_four : ∀ b < 256, (((b - (b / 2 &&& 85)) &&& 51) + ((b - (b / 2 &&& 85)) / 4 &&& 51)) ≤ 102 := by decide +kernel
theorem byte_count : ∀ b < 256, (let v := b - (b / 2 &&& 85); let u := (v &&& 51) + (v / 4 &&& 51); (u + u / 16) % 16 = ones 8 b) := by decide +kernel

/-- How many bits are 1 in each of the k bytes of x, as the bytes of one number. -/
def each : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => 256 * each k (x / 256) + ones 8 (x % 256)

theorem bytes_counted (k x : Nat) (hx : x < 256 ^ k) : eights k (fours k (twos k x)) = each k x := by
  induction k generalizing x with
  | zero => simp [eights, each, every]
  | succ k ih =>
    have hb : x % 256 < 256 := by omega
    have hh : x / 256 < 256 ^ k := by rw [Nat.pow_succ'] at hx; omega
    conv => lhs; rw [show x = 256 * (x / 256) + x % 256 by omega]
    rw [twos_step _ _ _ hb, fours_step _ _ _ (by omega), eights_step _ _ _ (byte_four _ hb) (fours_nibble _ _), ih _ hh]
    simp only [each, ← byte_count _ hb]

theorem ones_le (n m : Nat) : ones n m ≤ n := by
  induction n generalizing m with
  | zero => simp [ones]
  | succ n ih => have := ih (m / 2); simp only [ones]; omega

theorem ones_byte (n x : Nat) : ones (8 + n) x = ones 8 (x % 256) + ones n (x / 256) := by
  rw [ones_add]
  have := ones_low 8 (x / 256) (x % 256)
  rw [show 2 ^ 8 * (x / 256) + x % 256 = x by omega] at this
  rw [this]

/-- What the halves are added to, the bytes in the lowest. -/
def folded : Nat → Nat → Nat
  | 0, v => v
  | d + 1, v => folded d v + folded d v / 2 ^ (8 * 2 ^ d)

theorem folded_eight (x : Nat) : folded 0 (each 1 x) % 128 = ones 8 x := by
  have h := ones_byte 0 x
  have h1 := ones_le 8 (x % 256)
  simp only [folded, each, ones_none, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at *; omega

theorem folded_sixteen (x : Nat) : folded 1 (each 2 x) % 128 = ones 16 x := by
  rw [show (16 : Nat) = 8 + (8 + 0) from rfl, ones_byte, ones_byte]
  have h1 := ones_le 8 (x % 256)
  have h2 := ones_le 8 (x / 256 % 256)
  simp only [folded, each, ones_none, Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.zero_add]
  generalize ones 8 (x % 256) = a at *
  generalize ones 8 (x / 256 % 256) = b at *
  omega

theorem folded_thirty_two (x : Nat) : folded 2 (each 4 x) % 128 = ones 32 x := by
  rw [show (32 : Nat) = 8 + (8 + (8 + (8 + 0))) from rfl]
  simp only [ones_byte]
  have h1 := ones_le 8 (x % 256)
  have h2 := ones_le 8 (x / 256 % 256)
  have h3 := ones_le 8 (x / 256 / 256 % 256)
  have h4 := ones_le 8 (x / 256 / 256 / 256 % 256)
  simp only [folded, each, ones_none, Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.zero_add]
  generalize ones 8 (x % 256) = a at *
  generalize ones 8 (x / 256 % 256) = b at *
  generalize ones 8 (x / 256 / 256 % 256) = c at *
  generalize ones 8 (x / 256 / 256 / 256 % 256) = d at *
  generalize hv : 256 * (256 * (256 * d + c) + b) + a = v
  have hq0 : v / 256 = (b) + 256 * (c) + 65536 * (d) := by omega
  rw [hq0]
  generalize hu0 : v + ((b) + 256 * (c) + 65536 * (d)) = u0
  have e0 : u0 = (a + b) + 256 * (b + c) + 65536 * (c + d) + 16777216 * (d) := by omega
  have hq1 : u0 / 65536 = (c + d) + 256 * (d) := by omega
  rw [hq1]
  generalize hu1 : u0 + ((c + d) + 256 * (d)) = u1
  have e1 : u1 = (a + b + c + d) + 256 * (b + c + d) + 65536 * (c + d) + 16777216 * (d) := by omega
  omega

/-- Eight numbers of 8 bits, each no more than 8, are added up by three folds. -/
theorem three_folds {v v1 v2 v3 v4 v5 v6 v7 a b c d e f g : Nat} (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) (he : e ≤ 8)
    (hf : f ≤ 8) (hg : g ≤ 8) (h7 : v7 ≤ 8) (e0 : v = 256 * v1 + a) (e1 : v1 = 256 * v2 + b) (e2 : v2 = 256 * v3 + c) (e3 : v3 = 256 * v4 + d)
    (e4 : v4 = 256 * v5 + e) (e5 : v5 = 256 * v6 + f) (e6 : v6 = 256 * v7 + g) :
    (v + v / 256 + (v + v / 256) / 65536 + (v + v / 256 + (v + v / 256) / 65536) / 4294967296) % 128 =
      a + (b + (c + (d + (e + (f + (g + v7)))))) := by
  have q1 : v / 256 = v1 := by clear e1 e2 e3 e4 e5 e6; omega
  have q2 : (v + v1) / 65536 = v2 + v3 := by clear q1 e3 e4 e5 e6; omega
  have q3 : (v + v1 + (v2 + v3)) / 4294967296 = v4 + v5 + (v6 + v7) := by clear q1 q2; omega
  rw [q1, q2, q3]
  clear q1 q2 q3
  have m0 : v % 128 = a := by omega
  have m1 : v1 % 128 = b := by omega
  have m2 : v2 % 128 = c := by omega
  have m3 : v3 % 128 = d := by omega
  have m4 : v4 % 128 = e := by omega
  have m5 : v5 % 128 = f := by omega
  have m6 : v6 % 128 = g := by omega
  clear e0 e1 e2 e3 e4 e5 e6
  omega

theorem folded_sixty_four (x : Nat) : folded 3 (each 8 x) % 128 = ones 64 x := by
  rw [show (64 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) from rfl]
  simp only [ones_byte]
  have h1 := ones_le 8 (x % 256)
  have h2 := ones_le 8 (x / 256 % 256)
  have h3 := ones_le 8 (x / 256 / 256 % 256)
  have h4 := ones_le 8 (x / 256 / 256 / 256 % 256)
  have h5 := ones_le 8 (x / 256 / 256 / 256 / 256 % 256)
  have h6 := ones_le 8 (x / 256 / 256 / 256 / 256 / 256 % 256)
  have h7 := ones_le 8 (x / 256 / 256 / 256 / 256 / 256 / 256 % 256)
  have h8 := ones_le 8 (x / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256)
  simp only [folded, each, ones_none, Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.zero_add]
  exact three_folds h1 h2 h3 h4 h5 h6 h7 h8 rfl rfl rfl rfl rfl rfl rfl

/-- x stands for a number that is not below 0 and has room for three more bits
than 64. -/
def Is {w : Nat} (x : BitVec w) (m : Nat) : Prop := x.toNat = m ∧ m < 2 ^ 67

theorem is_of {w m : Nat} {x : BitVec w} (h : x.toInt = m) (hm : m < 2 ^ 64) : Is x m :=
  ⟨by have h1 := BitVec.toInt_eq_toNat_cond x; have := x.isLt; split at h1 <;> omega, by omega⟩

theorem of_is {w m : Nat} {x : BitVec w} (hw : 68 ≤ w) (h : Is x m) : x.toInt = m := by
  have h1 : 2 ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  rw [BitVec.toInt_eq_toNat_of_lt (by have := h.1; have := h.2; omega), h.1]

theorem is_and {w m n : Nat} {x y : BitVec w} (hx : Is x m) (hy : Is y n) : Is (x &&& y) (m &&& n) :=
  ⟨by rw [BitVec.toNat_and, hx.1, hy.1], Nat.lt_of_le_of_lt Nat.and_le_left hx.2⟩

theorem is_down {w m k : Nat} {x y : BitVec w} (hw : 68 ≤ w) (hx : Is x m) (hy : Is y k) : Is (x.sshiftRight' y) (m / 2 ^ k) := by
  have h1 : 2 ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2 : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt, hx.1]; have := hx.2; omega
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx.2⟩
  rw [BitVec.sshiftRight', hy.1, BitVec.sshiftRight_eq_of_msb_false h2, BitVec.toNat_ushiftRight, hx.1, Nat.shiftRight_eq_div_pow]

theorem is_sum {w m n : Nat} {x y : BitVec w} (hw : 68 ≤ w) (hx : Is x m) (hy : Is y n) (h : m + n < 2 ^ 67) : Is (x + y) (m + n) := by
  have h1 : 2 ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  exact ⟨by rw [BitVec.toNat_add, hx.1, hy.1, Nat.mod_eq_of_lt (by omega)], h⟩

theorem is_less {w m n : Nat} {x y : BitVec w} (hx : Is x m) (hy : Is y n) (h : n ≤ m) : Is (x + -y) (m - n) := by
  refine ⟨?_, by have := hx.2; omega⟩
  have h1 := x.isLt
  rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hx.1, hy.1]; exact h), hx.1, hy.1]

/-- `folded` over terms. -/
def foldedTerm {w : Nat} (by' : Nat → BitVec w) : Nat → BitVec w → BitVec w
  | 0, v => v
  | d + 1, v => foldedTerm by' d v + (foldedTerm by' d v).sshiftRight' (by' d)

theorem folded_le (d v : Nat) : folded d v ≤ 2 ^ d * v := by
  induction d with
  | zero => simp [folded]
  | succ d ih =>
    have h := Nat.div_le_self (folded d v) (2 ^ (8 * 2 ^ d))
    simp only [folded, Nat.pow_succ', Nat.mul_assoc]; omega

theorem is_folded {w d v : Nat} {y : BitVec w} {far : Nat → BitVec w} (hw : 68 ≤ w) (hd : d ≤ 3) (hy : Is y v) (hv : v < 2 ^ 64)
    (hf : ∀ e < d, Is (far e) (8 * 2 ^ e)) : Is (foldedTerm far d y) (folded d v) := by
  induction d with
  | zero => exact hy
  | succ d ih =>
    have h := ih (by omega) (fun e he => hf e (by omega))
    refine is_sum hw h (is_down hw h (hf d (by omega))) ?_
    have h1 := folded_le d v
    have h2 := Nat.div_le_self (folded d v) (2 ^ (8 * 2 ^ d))
    have h3 : 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ d * v ≤ 2 ^ 2 * v := Nat.mul_le_mul_right v h3
    omega

theorem every_lt (k : Nat) (c : Nat) (hc : c < 128) : every c k * 2 ≤ 256 ^ k - 1 := by
  induction k with
  | zero => simp [every]
  | succ k ih => have := Nat.pow_pos (n := k) (show 0 < 256 by decide); simp only [every, Nat.pow_succ']; omega

theorem each_lt (k x : Nat) : each k x < 256 ^ k := by
  induction k generalizing x with
  | zero => simp [each]
  | succ k ih => have := ih (x / 256); have := ones_le 8 (x % 256); simp only [each, Nat.pow_succ']; omega

/-- `summed` in Values.pia: piac's term for how many of the 8 * 2 ^ d bits of x
are 1. -/
theorem summed_right {w d m : Nat} {x one two four m1 m2 m3 last : BitVec w} {far : Nat → BitVec w} (hw : 68 ≤ w) (hd : d ≤ 3)
    (hx : x.toInt = m) (hm : m < 256 ^ 2 ^ d) (h1 : Is one 1) (h2 : Is two 2) (h4 : Is four 4)
    (hm1 : Is m1 (every 85 (2 ^ d))) (hm2 : Is m2 (every 51 (2 ^ d))) (hm3 : Is m3 (every 15 (2 ^ d))) (hl : Is last 127)
    (hf : ∀ e < d, Is (far e) (8 * 2 ^ e)) :
    let v := x + -(x.sshiftRight' one &&& m1)
    let u := (v &&& m2) + (v.sshiftRight' two &&& m2)
    (foldedTerm far d ((u + u.sshiftRight' four) &&& m3) &&& last).toInt = ones (8 * 2 ^ d) m := by
  intro v u
  have hk : 256 ^ 2 ^ d ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (show 2 ^ d ≤ 2 ^ 3 from Nat.pow_le_pow_right (by decide) hd)
  have hx' := is_of hx (by omega)
  have hle : m / 2 &&& every 85 (2 ^ d) ≤ m / 2 := Nat.and_le_left
  have hv : Is v (twos (2 ^ d) m) := is_less hx' (is_and (is_down hw hx' h1) hm1) (by omega)
  have hv' : twos (2 ^ d) m ≤ m := Nat.sub_le _ _
  have e2 := every_lt (2 ^ d) 51 (by decide)
  have ha : twos (2 ^ d) m &&& every 51 (2 ^ d) ≤ every 51 (2 ^ d) := Nat.and_le_right
  have hb : twos (2 ^ d) m / 4 &&& every 51 (2 ^ d) ≤ every 51 (2 ^ d) := Nat.and_le_right
  have hu : Is u (fours (2 ^ d) (twos (2 ^ d) m)) := is_sum hw (is_and hv hm2) (is_and (is_down hw hv h2) hm2) (by omega)
  have hu' : fours (2 ^ d) (twos (2 ^ d) m) < 2 ^ 64 := by unfold fours; omega
  have hz : Is ((u + u.sshiftRight' four) &&& m3) (eights (2 ^ d) (fours (2 ^ d) (twos (2 ^ d) m))) :=
    is_and (is_sum hw hu (is_down hw hu h4) (by omega)) hm3
  rw [bytes_counted _ _ hm] at hz
  have hz' := each_lt (2 ^ d) m
  have h := of_is hw (is_and (is_folded hw hd hz (by omega) hf) hl)
  rw [h, show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  match d, hd with
  | 0, _ => exact congrArg _ (folded_eight m)
  | 1, _ => exact congrArg _ (folded_sixteen m)
  | 2, _ => exact congrArg _ (folded_thirty_two m)
  | 3, _ => exact congrArg _ (folded_sixty_four m)

/-- The first of n places, from i on, that p is so of, or n. -/
def ladder {w : Nat} (test : Nat → Bool) (is : Nat → BitVec w) (n : Nat) : Nat → Nat → BitVec w
  | 0, _ => is n
  | k + 1, i => if test i then is i else ladder test is n k (i + 1)

/-- `ladder` in Values.pia: its term is the first place that has a 1. -/
theorem ladder_right {w n : Nat} {test : Nat → Bool} {is : Nat → BitVec w} (his : ∀ i ≤ n, (is i).toInt = i) (k i : Nat) (hi : i + k = n) :
    ∃ r : Nat, (ladder test is n k i).toInt = r ∧ i ≤ r ∧ r ≤ n ∧ (∀ j, i ≤ j → j < r → test j = false) ∧ (r < n → test r = true) := by
  induction k generalizing i with
  | zero => exact ⟨n, his n (Nat.le_refl n), by omega, Nat.le_refl n, fun j h1 h2 => by omega, fun h => by omega⟩
  | succ k ih =>
    unfold ladder
    by_cases h : test i = true
    · simp only [h, ite_true]
      exact ⟨i, his i (by omega), Nat.le_refl i, by omega, fun j h1 h2 => by omega, fun _ => h⟩
    · obtain ⟨r, h1, h2, h3, h4, h5⟩ := ih (i + 1) (by omega)
      simp only [h]
      refine ⟨r, h1, by omega, h3, fun j hj hr => ?_, h5⟩
      by_cases hij : j = i
      · subst hij; simpa using h
      · exact h4 j (by omega) hr

/-- `rung` in Values.pia: the test that piac writes is one of bit k. -/
theorem rung_right {w m k : Nat} {x one far : BitVec w} (hw : 68 ≤ w) (hx : x.toInt = m) (hm : m < 2 ^ 64) (h1 : Is one 1) (hf : Is far k) :
    (x.sshiftRight' far &&& one == one) = m.testBit k := by
  have h := is_and (is_down hw (is_of hx hm) hf) h1
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← Nat.and_one_is_mod, ← h.1, ← h1.1, ← BitVec.toNat_inj, h1.1]

/-- The same whatever number x has, as the bits that `clz` and `ctz` go by are
those of the term: a claim may ask them of a number that is in no type. -/
theorem rung_any {w k : Nat} {x one far : BitVec w} (h1 : one = 1#w) (hf : far.toNat = k) (hk : k < w) :
    (x.sshiftRight' far &&& one == one) = x.getLsbD k := by
  subst h1 hf
  have h0 : 0 < w := by omega
  have h : (x.sshiftRight' far)[0] = x[far.toNat] := by
    rw [← BitVec.getLsbD_eq_getElem, BitVec.sshiftRight_eq', BitVec.getLsbD_sshiftRight, ← BitVec.getLsbD_eq_getElem]
    simp [hk, Nat.pos_iff_ne_zero.mp h0]
  rw [BitVec.getLsbD_eq_getElem hk, ← h, Bool.eq_iff_iff, beq_iff_eq]
  constructor
  · intro e
    have e' := congrArg (fun v => BitVec.getLsbD v 0) e
    simpa [BitVec.getLsbD_eq_getElem h0, h0] using e'
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hz : i = 0
    · subst hz
      rw [BitVec.getLsbD_and, BitVec.getLsbD_eq_getElem h0, e, Bool.true_and]
    · simp [BitVec.getLsbD_one, hz]

#print axioms summed_right
#print axioms ladder_right
#print axioms rung_right
#print axioms rung_any
end Pia.Counts
