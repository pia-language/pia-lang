-- The Lean proofs of Pia.Float.Trig (ADR 0061, ADR 0067 X3): the model of
-- RealTrig, Mathlib's Real.sin and Real.cos, proving bounds, the Pythagorean
-- identity, degree-9/10 Taylor remainders on |r| <= 0.80, and quadrant
-- range reduction by pi / 2 for |k| <= 42003.

import Statements
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace TrigProofs

open Pia.Float.Trig

private theorem near_iff (a b c : ℝ) : near a b c = true ↔ |a - b| ≤ c := by
  simp [near, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem pi_div_two_near :
    |Real.pi / 2 - 15707963267948966 / 10000000000000000| ≤ 1 / 10000000000000000 := by
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem reduce_err (x r : ℝ) (m q : ℤ)
    (hm0 : -10500 ≤ m) (hm1 : m ≤ 10500) (hq0 : 0 ≤ q) (hq1 : q < 4)
    (hr : |r - (x - ((4 * m + q : ℤ) : ℝ) * (15707963267948966 / 10000000000000000))| ≤ 1 / 10000000000) :
    |x - ((4 * m + q : ℤ) : ℝ) * (Real.pi / 2) - r| ≤ 1 / 1000000000 := by
  have hk : |((4 * m + q : ℤ) : ℝ)| ≤ 42004 := by
    have hlo : (-42004 : ℝ) ≤ ((4 * m + q : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (-42004 : ℤ) ≤ 4 * m + q)
    have hhi : ((4 * m + q : ℤ) : ℝ) ≤ (42004 : ℝ) := by
      exact_mod_cast (by omega : 4 * m + q ≤ (42004 : ℤ))
    rw [abs_le]; exact ⟨hlo, hhi⟩
  set k : ℝ := ((4 * m + q : ℤ) : ℝ)
  have hpi := pi_div_two_near
  have heq : x - k * (Real.pi / 2) - r =
      -(r - (x - k * (15707963267948966 / 10000000000000000))) -
      k * (Real.pi / 2 - 15707963267948966 / 10000000000000000) := by ring
  rw [heq]
  have h1 : |-(r - (x - k * (15707963267948966 / 10000000000000000))) -
      k * (Real.pi / 2 - 15707963267948966 / 10000000000000000)|
      ≤ |-(r - (x - k * (15707963267948966 / 10000000000000000)))| +
        |k * (Real.pi / 2 - 15707963267948966 / 10000000000000000)| := abs_sub _ _
  rw [abs_neg, abs_mul] at h1
  have h2 : |k| * |Real.pi / 2 - 15707963267948966 / 10000000000000000| ≤
      42004 * (1 / 10000000000000000) :=
    mul_le_mul hk hpi (abs_nonneg _) (by norm_num)
  linarith

theorem reals : Pia.Float.Trig.reals := by
  refine ⟨{ rsin := Real.sin, rcos := Real.cos,
            qval := fun m q => ((4 * m + q : ℤ) : ℝ) * (15707963267948966 / 10000000000000000),
            norm2 := fun _ => 1,
            qval_def := fun _ _ _ => rfl,
            bounds := ?_, pythag_ax := ?_,
            taylor_sin := ?_, taylor_cos := ?_,
            reduce_sin := ?_, reduce_cos := ?_ }, rfl, rfl⟩
  · intro x
    exact ⟨Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos x, Real.cos_le_one x⟩
  · intro x
    have h := Real.sin_sq_add_cos_sq x
    exact ⟨by nlinarith [_root_.sq (Real.sin x), _root_.sq (Real.cos x)], rfl⟩
  · intro r ⟨h0, h1⟩
    rw [near_iff]
    have hr1 : ‖(r : ℂ) * Complex.I‖ ≤ 1 := by
      simp [abs_le]
      constructor <;> linarith
    have hb := Complex.exp_bound hr1 (n := 11) (by norm_num)
    have him : |(Complex.exp ((r : ℂ) * Complex.I) -
        ∑ i ∈ Finset.range 11, ((r : ℂ) * Complex.I) ^ i / (Nat.factorial i : ℂ)).im|
        ≤ ‖Complex.exp ((r : ℂ) * Complex.I) -
          ∑ i ∈ Finset.range 11, ((r : ℂ) * Complex.I) ^ i / (Nat.factorial i : ℂ)‖ :=
      Complex.abs_im_le_norm _
    have hsum : (Complex.exp ((r : ℂ) * Complex.I) -
        ∑ i ∈ Finset.range 11, ((r : ℂ) * Complex.I) ^ i / (Nat.factorial i : ℂ)).im
        = Real.sin r - tsin r := by
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
      simp [Finset.sum_range_succ, Nat.factorial, tsin, Pia.Float.Trig.sq, pow_succ]
      ring
    rw [hsum] at him
    have hnorm : ‖(r : ℂ) * Complex.I‖ = |r| := by simp
    rw [hnorm] at hb
    have hp : |r| ^ 11 ≤ (4 / 5 : ℝ) ^ 11 := by
      apply pow_le_pow_left₀ (abs_nonneg r)
      rw [abs_le]; constructor <;> linarith
    calc |Real.sin r - tsin r|
        ≤ |r| ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ))) := le_trans him hb
      _ ≤ (4 / 5 : ℝ) ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right hp; positivity
      _ ≤ 3 / 1000000000 := by norm_num [Nat.factorial]
  · intro r ⟨h0, h1⟩
    rw [near_iff]
    have hr1 : ‖(r : ℂ) * Complex.I‖ ≤ 1 := by
      simp [abs_le]
      constructor <;> linarith
    have hb := Complex.exp_bound hr1 (n := 12) (by norm_num)
    have hre : |(Complex.exp ((r : ℂ) * Complex.I) -
        ∑ i ∈ Finset.range 12, ((r : ℂ) * Complex.I) ^ i / (Nat.factorial i : ℂ)).re|
        ≤ ‖Complex.exp ((r : ℂ) * Complex.I) -
          ∑ i ∈ Finset.range 12, ((r : ℂ) * Complex.I) ^ i / (Nat.factorial i : ℂ)‖ :=
      Complex.abs_re_le_norm _
    have hsum : (Complex.exp ((r : ℂ) * Complex.I) -
        ∑ i ∈ Finset.range 12, ((r : ℂ) * Complex.I) ^ i / (Nat.factorial i : ℂ)).re
        = Real.cos r - tcos r := by
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]
      simp [Finset.sum_range_succ, Nat.factorial, tcos, Pia.Float.Trig.sq, pow_succ]
      ring
    rw [hsum] at hre
    have hnorm : ‖(r : ℂ) * Complex.I‖ = |r| := by simp
    rw [hnorm] at hb
    have hp : |r| ^ 12 ≤ (4 / 5 : ℝ) ^ 12 := by
      apply pow_le_pow_left₀ (abs_nonneg r)
      rw [abs_le]; constructor <;> linarith
    calc |Real.cos r - tcos r|
        ≤ |r| ^ 12 * ((Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * (12 : ℝ))) := le_trans hre hb
      _ ≤ (4 / 5 : ℝ) ^ 12 * ((Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * (12 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right hp; positivity
      _ ≤ 1 / 1000000000 := by norm_num [Nat.factorial]
  · intro x m q r ⟨hm0, hm1, hq0, hq1, hr⟩
    rw [near_iff] at hr ⊢
    set D := x - ((4 * m + q : ℤ) : ℝ) * (Real.pi / 2) - r with hD
    have hDb : |D| ≤ 1 / 1000000000 := reduce_err x r m q hm0 hm1 hq0 hq1 hr
    have hx : x = (r + D + (q : ℝ) * (Real.pi / 2)) + (m : ℤ) * (2 * Real.pi) := by
      rw [hD]; push_cast; ring
    rw [hx, Real.sin_add_int_mul_two_pi]
    interval_cases q
    · simp only [qsin, Int.cast_zero, zero_mul, add_zero]
      calc |Real.sin (r + D) - Real.sin r| ≤ |(r + D) - r| := Real.abs_sin_sub_sin_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
    · simp only [qsin, Int.cast_one, one_mul, one_ne_zero, Real.sin_add_pi_div_two]
      calc |Real.cos (r + D) - Real.cos r| ≤ |(r + D) - r| := Real.abs_cos_sub_cos_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
    · have h2 : r + D + ((2 : ℤ) : ℝ) * (Real.pi / 2) = (r + D) + Real.pi := by push_cast; ring
      rw [h2, Real.sin_add_pi]
      simp only [qsin, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, zero_sub]
      calc |-Real.sin (r + D) - -Real.sin r| = |Real.sin (r + D) - Real.sin r| := by
            rw [show -Real.sin (r + D) - -Real.sin r = -(Real.sin (r + D) - Real.sin r) by ring, abs_neg]
        _ ≤ |(r + D) - r| := Real.abs_sin_sub_sin_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
    · have h3 : r + D + ((3 : ℤ) : ℝ) * (Real.pi / 2) = ((r + D) + Real.pi / 2) + Real.pi := by
        push_cast; ring
      rw [h3, Real.sin_add_pi, Real.sin_add_pi_div_two]
      simp only [qsin, show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
        show (3 : ℤ) ≠ 2 by decide, zero_sub]
      calc |-Real.cos (r + D) - -Real.cos r| = |Real.cos (r + D) - Real.cos r| := by
            rw [show -Real.cos (r + D) - -Real.cos r = -(Real.cos (r + D) - Real.cos r) by ring, abs_neg]
        _ ≤ |(r + D) - r| := Real.abs_cos_sub_cos_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
  · intro x m q r ⟨hm0, hm1, hq0, hq1, hr⟩
    rw [near_iff] at hr ⊢
    set D := x - ((4 * m + q : ℤ) : ℝ) * (Real.pi / 2) - r with hD
    have hDb : |D| ≤ 1 / 1000000000 := reduce_err x r m q hm0 hm1 hq0 hq1 hr
    have hx : x = (r + D + (q : ℝ) * (Real.pi / 2)) + (m : ℤ) * (2 * Real.pi) := by
      rw [hD]; push_cast; ring
    rw [hx, Real.cos_add_int_mul_two_pi]
    interval_cases q
    · simp only [qcos, Int.cast_zero, zero_mul, add_zero]
      calc |Real.cos (r + D) - Real.cos r| ≤ |(r + D) - r| := Real.abs_cos_sub_cos_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
    · simp only [qcos, Int.cast_one, one_mul, one_ne_zero, Real.cos_add_pi_div_two, zero_sub]
      calc |-Real.sin (r + D) - -Real.sin r| = |Real.sin (r + D) - Real.sin r| := by
            rw [show -Real.sin (r + D) - -Real.sin r = -(Real.sin (r + D) - Real.sin r) by ring, abs_neg]
        _ ≤ |(r + D) - r| := Real.abs_sin_sub_sin_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
    · have h2 : r + D + ((2 : ℤ) : ℝ) * (Real.pi / 2) = (r + D) + Real.pi := by push_cast; ring
      rw [h2, Real.cos_add_pi]
      simp only [qcos, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, zero_sub]
      calc |-Real.cos (r + D) - -Real.cos r| = |Real.cos (r + D) - Real.cos r| := by
            rw [show -Real.cos (r + D) - -Real.cos r = -(Real.cos (r + D) - Real.cos r) by ring, abs_neg]
        _ ≤ |(r + D) - r| := Real.abs_cos_sub_cos_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb
    · have h3 : r + D + ((3 : ℤ) : ℝ) * (Real.pi / 2) = ((r + D) + Real.pi / 2) + Real.pi := by
        push_cast; ring
      rw [h3, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
      simp only [qcos, show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
        show (3 : ℤ) ≠ 2 by decide]
      calc |Real.sin (r + D) - Real.sin r| ≤ |(r + D) - r| := Real.abs_sin_sub_sin_le _ _
        _ = |D| := by ring_nf
        _ ≤ 1 / 1000000000 := hDb

end TrigProofs
