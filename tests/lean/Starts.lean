/-
Where buffers are in memory (tools/pia-check/Starts.pia, ADR 0122, amendment 1,
and ADR 0148).

A buffer is at an address, has so many elements, and each takes `size` bytes. A
part of it starts so many elements on (`Part`). `Lies` is what is so of every
buffer that a program has: all of it is in the address space, and it is aligned
for its elements, unless it has none. That of an `unsafe view` rests on what the
program says of the memory, which the trust report lists.

`sunk_right` is where a part of a part is, and `on_from_right` that the term for
it, over bit vectors, is that address. `starts_right` is the constant that stands
for where a buffer starts, as the first address of a part of it says, and
`owner_needed` that one constant is no two buffers' at once. `fits_right`,
`straight_right`, `topped_right` and `begun_right` are the facts that no goal
claims, and `summed_right` that a sum of bytes that a contract asks for is an
address, where `sum_needed` is one that is not; `sort_needed` is one in a sort that has no room for it. `evened_right` is how long
a view is once an `assert` has said that its address is a multiple of 2, 4 or 8,
and `assert_needed` that it takes one.
-/
namespace Pia.Starts

/-- x stands for n, a number of b bits. -/
def Right {w : Nat} (x : BitVec w) (n : Int) (b : Nat) : Prop := x.toInt = n ∧ n.natAbs < 2 ^ b

structure Buffer where
  at_ : Nat
  long : Nat
  size : Nat

def Lies (b : Buffer) : Prop :=
  b.at_ + b.long * b.size ≤ 2 ^ 64 - 1 ∧ (b.long = 0 ∨ b.at_ % b.size = 0)

/-- x is the part of y from element i on, as a slice's goal has it: i is no more
than the elements of y. -/
def Part (x y : Buffer) (i : Nat) : Prop :=
  x.at_ = y.at_ + i * y.size ∧ x.size = y.size ∧ i + x.long ≤ y.long

/-- `sunk` in Starts.pia: x is a part of a part of r, and k is the sum of how
many elements on each starts. -/
inductive Sunk : Buffer → Buffer → Nat → Prop
  | one {x r i} : Part x r i → Sunk x r i
  | more {x y r i k} : Part x y i → Sunk y r k → Sunk x r (k + i)

theorem sunk_right {x r : Buffer} {k : Nat} (h : Sunk x r k) : Part x r k := by
  induction h with
  | one h => exact h
  | more h _ ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨g1, g2, g3⟩ := ih
    refine ⟨?_, by omega, by omega⟩
    rw [h1, g1, g2, Nat.add_mul, Nat.add_assoc]

/-- A part of a buffer that lies in memory does too. -/
theorem part_lies {x r : Buffer} {k : Nat} (h : Part x r k) (hr : Lies r) : Lies x := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2⟩ := hr
  have m : (k + x.long) * r.size ≤ r.long * r.size := Nat.mul_le_mul_right _ h3
  rw [Nat.add_mul] at m
  refine ⟨by rw [h1, h2]; omega, ?_⟩
  cases g2 with
  | inl g => left; omega
  | inr g => right; rw [h1, h2, Nat.add_mul_mod_self_right]; exact g

theorem kept {w : Nat} {n : Int} (h : n.natAbs < 2 ^ 79) (hw : 80 ≤ w) : n.bmod (2 ^ w) = n := by
  have h1 : (2 : Nat) ^ 79 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le <;> omega

theorem add_term {w : Nat} {x y : BitVec w} {m n : Nat} (hx : x.toInt = m) (hy : y.toInt = n)
    (h : m + n < 2 ^ 79) (hw : 80 ≤ w) : (x + y).toInt = (m + n : Nat) := by
  rw [BitVec.toInt_add, hx, hy, ← Int.natCast_add]
  exact kept (by rw [Int.natAbs_natCast]; exact h) hw

theorem mul_term {w : Nat} {x y : BitVec w} {m n : Nat} (hx : x.toInt = m) (hy : y.toInt = n)
    (h : m * n < 2 ^ 79) (hw : 80 ≤ w) : (x * y).toInt = (m * n : Nat) := by
  rw [BitVec.toInt_mul, hx, hy, ← Int.natCast_mul]
  exact kept (by rw [Int.natAbs_natCast]; exact h) hw

/-- `on_from` in Starts.pia: the term for where x starts. t stands for k, and
the term adds the first element's index, 0, to that. -/
theorem on_from_right {w k : Nat} {p t o z : BitVec w} {x r : Buffer} (h : Sunk x r k) (hr : Lies r)
    (hp : p.toInt = r.at_) (ht : t.toInt = k) (ho : o.toInt = (0 : Nat)) (hz : z.toInt = r.size)
    (hs : 0 < r.size) (hw : 80 ≤ w) : Right (p + (t + o) * z) x.at_ 64 := by
  have hx := sunk_right h
  have lies := (part_lies hx hr).1
  have h1 := hx.1
  have big : (2 : Nat) ^ 64 - 1 < 2 ^ 79 := by decide
  have ks : k ≤ k * r.size := Nat.le_mul_of_pos_right _ hs
  have a1 : (t + o).toInt = (k + 0 : Nat) := add_term ht ho (by omega) hw
  have a2 : ((t + o) * z).toInt = ((k + 0) * r.size : Nat) := mul_term a1 hz (by simp only [Nat.add_zero]; omega) hw
  have a3 := add_term hp a2 (by simp only [Nat.add_zero]; omega) hw
  refine ⟨by rw [a3, Nat.add_zero, h1], ?_⟩
  have e : (2 : Nat) ^ 64 - 1 < 2 ^ 64 := by decide
  simp only [Int.natAbs_natCast]
  omega

/-- `starts`: the constant p has no other meaning, so let it be where r starts.
Then the first address that is asked for, of a part x of r, has the right term,
and so has each later one that is worked out from p. -/
theorem starts_right {w : Nat} (r : Buffer) (hr : Lies r) (hw : 80 ≤ w) :
    ∃ p : BitVec w, p.toInt = r.at_ ∧ ∀ (x : Buffer) (k : Nat) (t o z : BitVec w), Sunk x r k → t.toInt = k →
      o.toInt = (0 : Nat) → z.toInt = r.size → 0 < r.size → Right (p + (t + o) * z) x.at_ 64 := by
  have big : (2 : Nat) ^ 64 - 1 < 2 ^ 79 := by decide
  have h : (BitVec.ofInt w r.at_).toInt = r.at_ := by
    rw [BitVec.toInt_ofInt]
    exact kept (by have := hr.1; simp only [Int.natAbs_natCast]; omega) hw
  exact ⟨BitVec.ofInt w r.at_, h, fun _ _ _ _ _ hx ht ho hz hs => on_from_right hx hr h ht ho hz hs hw⟩

/-- One constant for two buffers would say that they start at one place. -/
theorem owner_needed : ∃ a b : Buffer, Lies a ∧ Lies b ∧ ¬ ∃ p : BitVec 132, p.toInt = a.at_ ∧ p.toInt = b.at_ := by
  refine ⟨⟨0, 1, 1⟩, ⟨8, 1, 1⟩, by unfold Lies; decide, by unfold Lies; decide, ?_⟩
  rintro ⟨p, h1, h2⟩
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- `fits`: a buffer's start and the bytes of its elements add up to no more
than the greatest address. -/
theorem fits_right {w : Nat} {s n z m : BitVec w} {b : Buffer} (h : Lies b) (hs : s.toInt = b.at_)
    (hn : n.toInt = b.long) (hz : z.toInt = b.size) (hm : m.toInt = ((2 ^ 64 - 1 : Nat) : Int)) (hw : 80 ≤ w) :
    BitVec.sle (s + n * z) m = true := by
  have big : (2 : Nat) ^ 64 - 1 < 2 ^ 79 := by decide
  have h1 := h.1
  have a := mul_term hn hz (by omega) hw
  rw [BitVec.sle, add_term hs a (by omega) hw, hm]
  exact decide_eq_true (by exact_mod_cast h1)

/-- `topped`: its start alone is no more than that. -/
theorem topped_right {w : Nat} {s m : BitVec w} {b : Buffer} (h : Lies b) (hs : s.toInt = b.at_)
    (hm : m.toInt = ((2 ^ 64 - 1 : Nat) : Int)) : BitVec.sle s m = true := by
  have h1 := h.1
  rw [BitVec.sle, hs, hm]
  exact decide_eq_true (by exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) h1)

/-- `straight`: it has no elements, or what is left of its start is 0. -/
theorem straight_right {w : Nat} {n r o : BitVec w} {b : Buffer} (h : Lies b) (hn : n.toInt = b.long)
    (hr : r.toInt = ((b.at_ % b.size : Nat) : Int)) (ho : o.toInt = 0) : n = o ∨ r = o := by
  cases h.2 with
  | inl h => left; exact BitVec.eq_of_toInt_eq (by rw [hn, ho, h]; rfl)
  | inr h => right; exact BitVec.eq_of_toInt_eq (by rw [hr, ho, h]; rfl)

/-- `begun`: a view starts at the address that it was asked for at. -/
theorem begun_right {w : Nat} {s a : BitVec w} {b : Buffer} (hs : s.toInt = b.at_) (ha : a.toInt = b.at_) : s = a :=
  BitVec.eq_of_toInt_eq (hs.trans ha.symm)

/-- `summed`: a contract asks for the sum of two numbers of bytes, so many are
lent, and neither is more than the greatest address less the other. -/
theorem summed_right {w y z : Nat} {a s m : BitVec w} {b : Buffer} (h : Lies b) (hb : b.size = 1)
    (hn : b.long = y + z) (ha : a.toInt = y) (hs : s.toInt = z) (hm : m.toInt = ((2 ^ 64 - 1 : Nat) : Int)) (hw : 80 ≤ w) :
    BitVec.sle a (m + -s) = true := by
  have big : (2 : Nat) ^ 64 - 1 < 2 ^ 79 := by decide
  have h1 := h.1
  rw [hb, Nat.mul_one] at h1
  have g : (m + -s).toInt = ((2 ^ 64 - 1 : Nat) : Int) - z := by
    rw [← BitVec.sub_eq_add_neg, BitVec.toInt_sub, hm, hs]
    exact kept (by omega) hw
  rw [BitVec.sle, ha, g]
  exact decide_eq_true (by omega)

/-- What a sum leaves past the greatest number is lent as well, so the rule needs
the sum itself. -/
theorem sum_needed : ∃ (y z : Nat) (b : Buffer), Lies b ∧ b.size = 1 ∧ b.long = (y + z) % 2 ^ 64 ∧
    ¬ y ≤ 2 ^ 64 - 1 - z :=
  ⟨2, 2 ^ 64 - 1, ⟨0, 1, 1⟩, by unfold Lies; decide, rfl, by decide, by decide⟩

/-- In a sort of 64 bits the greatest address is below 0, so not even the first
is no more than it. -/
theorem sort_needed : ∃ b : Buffer, Lies b ∧
    BitVec.sle (BitVec.ofNat 64 b.at_) (BitVec.ofNat 64 (2 ^ 64 - 1)) = false :=
  ⟨⟨0, 1, 1⟩, by unfold Lies; decide, by decide⟩

/-- `evened` in Starts.pia: an `assert` that t is a multiple of z, which is 2, 4
or 8, makes the term for a view's length what was asked for. m is z less 1. -/
theorem evened_right {w v : Nat} {t m z : BitVec w} {n : BitVec v} (hw : 80 ≤ w)
    (hp : m = 1#w ∧ z = 2#w ∨ m = 3#w ∧ z = 4#w ∨ m = 7#w ∧ z = 8#w) (h : t.srem z = 0#w) :
    (if t &&& m = 0#w then n else 0#v) = n := by
  have low : ∀ k : Nat, k < 4 → m = BitVec.ofNat w (2 ^ k - 1) → z = BitVec.ofNat w (2 ^ k) → t &&& m = 0#w := by
    intro k hk hm hz
    have big : 2 ^ k < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have whole : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hzi : z.toInt = ((2 ^ k : Nat) : Int) := by
      rw [hz, BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have h0 : t.toInt.tmod ((2 ^ k : Nat) : Int) = 0 := by
      rw [← hzi, ← BitVec.toInt_srem, h, BitVec.toInt_zero]
    have hd : ((2 ^ k : Nat) : Int) ∣ t.toInt := Int.dvd_of_tmod_eq_zero h0
    have hs : ((2 ^ k : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
    have hn : ((2 ^ k : Nat) : Int) ∣ (t.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond] at hd
      split at hd
      · exact hd
      · have := Int.dvd_add hd hs; simpa using this
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
    simpa using Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hn)
  have g : t &&& m = 0#w := by
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact low 1 (by decide) a b
    · exact low 2 (by decide) a b
    · exact low 3 (by decide) a b
  rw [ite_eq_left g]

/-- Without the `assert`, the view may have none. -/
theorem assert_needed : ∃ t n : BitVec 132, (if t &&& 7#132 = 0#132 then n else 0#132) ≠ n :=
  ⟨1#132, 1#132, by decide⟩

end Pia.Starts
