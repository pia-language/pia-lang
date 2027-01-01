/-
That a view of a buffer as another type stays in the buffer
(tools/pia-check/Within.pia, ADR 0148).

`Code` says of each value which operation made it, as in Lends.lean, and `Exact`
is what is so of a run. The code's goals say of a sum or a product with
`overflow=0` that it is the exact one, and of a slice that it is within what it
is a slice of. `wraps` is a product that may be less than the exact one.

`within_right` is that every byte of the view's elements, of `size` bytes each,
is one of the buffer that the view is made of, and `beside_right` is the same of
another view at the same address with as many elements that are no larger.
`exact_needed`, `bytes_needed` and `size_needed` are conditions that it does not
do without: that the product a slice's end is made of does not wrap, that the
buffer sliced is one of bytes, and that the view's elements are no larger than
the file says.
-/
namespace Pia.Within

inductive Op
  | steady (c : Nat)
  | keeps (v : Nat)
  | sum (v w : Nat)
  | times (v w : Nat)
  | wraps (v w : Nat)
  | quotient (v w : Nat)
  | len (b : Nat)
  | address (b : Nat)
  | slice (b lo hi : Nat)
  | view (a n : Nat)

abbrev Code := Nat → Option Op

/-- A run: the number that a value is, or where the buffer that it is starts and
how many elements it has. -/
structure Run where
  num : Nat → Nat
  at_ : Nat → Nat
  long : Nat → Nat

/-- `fixed` is what the constants and the sizes of types are. -/
def Exact (fixed : Nat → Nat) (k : Code) (r : Run) : Prop :=
  ∀ v op, k v = some op → match op with
    | .steady c => r.num v = fixed c
    | .keeps w => r.num v = r.num w
    | .sum a b => r.num v = r.num a + r.num b
    | .times a b => r.num v = r.num a * r.num b
    | .wraps a b => r.num v ≤ r.num a * r.num b
    | .quotient a b => r.num v = r.num a / r.num b
    | .len b => r.num v = r.long b
    | .address b => r.num v = r.at_ b
    | .slice _ lo hi => r.long v = r.num hi - r.num lo
    | .view a n => r.at_ v = r.num a ∧ r.long v = r.num n

inductive Bare (k : Code) : Nat → Nat → Prop
  | same {v} : Bare k v v
  | keeps {v w b} : k v = some (.keeps w) → Bare k w b → Bare k v b

inductive One (k : Code) (v w : Nat) : Prop
  | same {a} : Bare k v a → Bare k w a → One k v w
  | steady {a b c} : Bare k v a → Bare k w b → k a = some (.steady c) → k b = some (.steady c) → One k v w
  | address {a b x} : Bare k v a → Bare k w b → k a = some (.address x) → k b = some (.address x) → One k v w

/-- `each`: v is the constant m. -/
def Each (k : Code) (m v : Nat) : Prop := ∃ a, Bare k v a ∧ k a = some (.steady m)

/-- `long`. -/
def Long (k : Code) (b v : Nat) : Prop := ∃ a, Bare k v a ∧ k a = some (.len b)

/-- `within`: the view of n elements at a is made of the buffer b, whose
elements take `of_` bytes each, and its own `size`, and m is what the file says. -/
inductive Within (fixed : Nat → Nat) (k : Code) (m size : Nat) (of_ : Nat → Nat) (b a n : Nat) : Prop
  /-- `cut`, from the start and from further on. -/
  | cut_first {x o lo hi h c e none} : Bare k a x → k x = some (.address b) → size ≤ fixed m → of_ b = 1 →
      k b = some (.slice o lo hi) → fixed none = 0 → Each k none lo → Bare k hi h → k h = some (.times c e) →
      One k c n → Each k m e → Within fixed k m size of_ b a n
  | cut {x o lo hi h base more t c e} : Bare k a x → k x = some (.address b) → size ≤ fixed m → of_ b = 1 →
      k b = some (.slice o lo hi) → Bare k hi h → k h = some (.sum base more) → One k base lo →
      Bare k more t → k t = some (.times c e) → One k c n → Each k m e → Within fixed k m size of_ b a n
  /-- `fitted`. -/
  | fitted {x o l e} : Bare k a x → k x = some (.address b) → size ≤ fixed m → of_ b = 1 →
      Bare k n o → k o = some (.quotient l e) → Long k b l → Each k m e → Within fixed k m size of_ b a n
  /-- `spread_out`. -/
  | spread_out {x o l e} : Bare k a x → k x = some (.address b) → size = 1 → fixed m ≤ of_ b →
      Bare k n o → k o = some (.wraps l e) → Long k b l → Each k m e → Within fixed k m size of_ b a n

variable {fixed : Nat → Nat} {k : Code} {r : Run}

theorem bare_right {v b : Nat} (e : Exact fixed k r) (h : Bare k v b) : r.num v = r.num b := by
  induction h with
  | same => rfl
  | keeps h _ ih => exact (e _ _ h).trans ih

theorem one_right {v w : Nat} (e : Exact fixed k r) (h : One k v w) : r.num v = r.num w := by
  cases h with
  | same h g => rw [bare_right e h, bare_right e g]
  | steady h g i j => rw [bare_right e h, bare_right e g, e _ _ i, e _ _ j]
  | address h g i j => rw [bare_right e h, bare_right e g, e _ _ i, e _ _ j]

theorem each_right {m v : Nat} (e : Exact fixed k r) (h : Each k m v) : r.num v = fixed m := by
  obtain ⟨a, h, g⟩ := h
  rw [bare_right e h]; exact e _ _ g

theorem long_right {b v : Nat} (e : Exact fixed k r) (h : Long k b v) : r.num v = r.long b := by
  obtain ⟨a, h, g⟩ := h
  rw [bare_right e h]; exact e _ _ g

/-- The bytes that n elements of `size` bytes from `start` on take. -/
def Takes (start size n x : Nat) : Prop := start ≤ x ∧ x < start + n * size

theorem takes_less {start size size' n n' x : Nat} (h : n * size ≤ n' * size') (t : Takes start size n x) :
    Takes start size' n' x := by
  unfold Takes at *; omega

theorem within_right {m size b a n : Nat} {of_ : Nat → Nat} (e : Exact fixed k r)
    (h : Within fixed k m size of_ b a n) (x : Nat) (t : Takes (r.num a) size (r.num n) x) :
    Takes (r.at_ b) (of_ b) (r.long b) x := by
  have start : r.num a = r.at_ b := by
    cases h with
    | cut_first h g => rw [bare_right e h]; exact e _ _ g
    | cut h g => rw [bare_right e h]; exact e _ _ g
    | fitted h g => rw [bare_right e h]; exact e _ _ g
    | spread_out h g => rw [bare_right e h]; exact e _ _ g
  rw [start] at t
  refine takes_less ?_ t
  cases h with
  | cut_first _ _ hs ho hb hz h0 hh ht hn he =>
    have h1 : r.long b = _ := e _ _ hb
    have h2 := each_right e h0
    have h3 := bare_right e hh
    have h4 : r.num _ = _ := e _ _ ht
    rw [one_right e hn, each_right e he] at h4
    rw [ho, h1, h2, h3, h4, hz]
    simpa using Nat.mul_le_mul_left (r.num n) hs
  | cut _ _ hs ho hb hh hu hl hm ht hn he =>
    have h1 : r.long b = _ := e _ _ hb
    have h3 := bare_right e hh
    have h4 : r.num _ = _ := e _ _ hu
    have h5 : r.num _ = _ := e _ _ ht
    rw [one_right e hn, each_right e he] at h5
    have h6 := Nat.mul_le_mul_left (r.num n) hs
    rw [ho, h1, h3, h4, one_right e hl, bare_right e hm, h5]
    omega
  | fitted _ _ hs ho hn hq hl he =>
    have h1 : r.num _ = _ := e _ _ hq
    rw [long_right e hl, each_right e he] at h1
    rw [ho, bare_right e hn, h1, Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hs) (Nat.div_mul_le_self _ _)
  | spread_out _ _ hs ho hn hq hl he =>
    have h1 : r.num _ ≤ _ := e _ _ hq
    rw [long_right e hl, each_right e he] at h1
    rw [hs, bare_right e hn, Nat.mul_one]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ ho)

/-- `beside`: a view y of n elements at a, and another of `n'` at `a'`, whose
elements are parts of those of y. -/
theorem beside_right {y a n a' n' size size' : Nat} (e : Exact fixed k r) (hy : k y = some (.view a n))
    (ha : One k a' a) (hn : One k n' n ∨ Long k y n') (hs : size' ≤ size) (x : Nat)
    (t : Takes (r.num a') size' (r.num n') x) : Takes (r.num a) size (r.num n) x := by
  have h1 : r.num n' = r.num n := by
    cases hn with
    | inl h => exact one_right e h
    | inr h => rw [long_right e h]; exact (e _ _ hy).2
  rw [one_right e ha, h1] at t
  exact takes_less (Nat.mul_le_mul_left _ hs) t

/-- In eight bits 33 * 8 wraps to 8, and a slice of eight bytes does not hold 33
elements of eight. -/
theorem exact_needed : ∃ n : Nat, ¬ ∀ x, Takes 0 8 n x → Takes 0 1 (n * 8 % 2 ^ 8) x :=
  ⟨33, fun h => by have := h 8 (by unfold Takes; omega); unfold Takes at this; omega⟩

/-- A buffer of eight elements that take no bytes does not hold an element of
eight bytes. -/
theorem bytes_needed : ¬ ∀ x, Takes 0 8 (8 / 8) x → Takes 0 0 8 x :=
  fun h => by have := h 0 (by unfold Takes; omega); unfold Takes at this; omega

/-- Two elements of eight bytes are not within the eight bytes that two of four
take. -/
theorem size_needed : ¬ ∀ x, Takes 0 8 2 x → Takes 0 1 (2 * 4) x :=
  fun h => by have := h 8 (by unfold Takes; omega); unfold Takes at this; omega

end Pia.Within
