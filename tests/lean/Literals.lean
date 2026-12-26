/-
Which of two numbers that piac wrote is the greater (ADR 0122, amendment 1).
tools/pia-check/Literals.pia compares the decimal text of two literals, however
wide they are. This file proves that what it finds is so of the numbers:

1. `no_more_sound`: of two with as many digits, by the first that differs.
2. `longer_sound`: of two where one has more, and does not start with 0.
3. `under_sound`: of two with their signs.
4. `less_sound`: of two that are not the same, with their signs; and
   `minus_needed`: `-0` is no less than `0`.
5. `zero_needed`: a longer number that starts with 0 may be the smaller.

What it takes as given: that MLIR prints a bit-vector as the signed number it
is, which `smt.bv.cmp` compares as signed for its first four kinds.
-/
namespace Pia.Literals

/-- The number that digits spell, from the first. -/
def val (ds : List Nat) : Nat := ds.foldl (fun n d => 10 * n + d) 0

theorem foldl_val (ds : List Nat) : ∀ n,
    ds.foldl (fun n d => 10 * n + d) n = n * 10 ^ ds.length + val ds := by
  induction ds with
  | nil => intro n; simp [val]
  | cons d ds ih =>
      intro n
      simp only [List.foldl_cons, List.length_cons, val]
      rw [ih, ih (10 * 0 + d), Nat.pow_succ]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
      have : 10 * n * 10 ^ ds.length = n * (10 ^ ds.length * 10) := by
        rw [Nat.mul_comm 10 n, Nat.mul_assoc, Nat.mul_comm 10]
      omega

theorem val_cons (d : Nat) (ds : List Nat) : val (d :: ds) = d * 10 ^ ds.length + val ds := by
  have := foldl_val ds (10 * 0 + d)
  simpa [val] using this

def Digits (ds : List Nat) : Prop := ∀ d ∈ ds, d ≤ 9

theorem val_lt {ds : List Nat} (h : Digits ds) : val ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [val]
  | cons d ds ih =>
      rw [val_cons, List.length_cons, Nat.pow_succ]
      have h1 := ih fun x hx => h x (by simp [hx])
      have h2 : d * 10 ^ ds.length ≤ 9 * 10 ^ ds.length := Nat.mul_le_mul_right _ (h d (by simp))
      omega

/-- `no_more`: by the first digit that differs. -/
def NoMore : List Nat → List Nat → Prop
  | [], [] => True
  | d :: ds, e :: es => d < e ∨ (d = e ∧ NoMore ds es)
  | _, _ => False

theorem no_more_sound : ∀ {ds es : List Nat}, Digits ds → ds.length = es.length → NoMore ds es →
    val ds ≤ val es
  | [], [], _, _, _ => Nat.le_refl _
  | d :: ds, e :: es, hd, hl, h => by
      have hl' : ds.length = es.length := by simpa using hl
      have hd' : Digits ds := fun x hx => hd x (by simp [hx])
      rw [val_cons, val_cons, hl']
      rcases h with h | ⟨rfl, h⟩
      · have h1 := val_lt hd'
        rw [hl'] at h1
        have h2 : (d + 1) * 10 ^ es.length ≤ e * 10 ^ es.length := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul] at h2
        omega
      · exact Nat.add_le_add_left (no_more_sound hd' hl' h) _

theorem longer_sound {ds : List Nat} {e : Nat} {es : List Nat} (hd : Digits ds)
    (hl : ds.length < (e :: es).length) (he : e ≠ 0) : val ds ≤ val (e :: es) := by
  have h1 := val_lt hd
  have h2 : 10 ^ ds.length ≤ 10 ^ es.length := Nat.pow_le_pow_right (by omega) (by simpa using Nat.lt_succ_iff.1 hl)
  have h3 : 1 * 10 ^ es.length ≤ e * 10 ^ es.length := Nat.mul_le_mul_right _ (by omega)
  rw [val_cons]
  omega

/-- `no_greater`: neither has a sign. -/
def NoGreater (ds es : List Nat) : Prop :=
  (ds.length < es.length ∧ es.head? ≠ some 0) ∨ (ds.length = es.length ∧ NoMore ds es)

theorem no_greater_sound {ds es : List Nat} (hd : Digits ds) (h : NoGreater ds es) :
    val ds ≤ val es := by
  rcases h with ⟨hl, h0⟩ | ⟨hl, h⟩
  · cases es with
    | nil => simp at hl
    | cons e es => exact longer_sound hd hl (by simpa using h0)
  · exact no_more_sound hd hl h

/-- A number as it is written: whether a `-` is first, and the digits. -/
structure Written where
  minus : Bool
  digits : List Nat
  ok : Digits digits

def Written.num (w : Written) : Int := if w.minus then -(val w.digits : Int) else val w.digits

/-- `under`. -/
def Under (s t : Written) : Prop :=
  if s.minus then (if t.minus then NoGreater t.digits s.digits else True)
  else t.minus = false ∧ NoGreater s.digits t.digits

theorem under_sound {s t : Written} (h : Under s t) : s.num ≤ t.num := by
  unfold Under at h
  unfold Written.num
  cases hs : s.minus <;> cases ht : t.minus <;> simp [hs, ht] at h ⊢
  · exact no_greater_sound s.ok h
  · exact no_greater_sound t.ok h

theorem no_more_back : ∀ {ds es : List Nat}, Digits ds → ds.length = es.length →
    NoMore ds es → val es ≤ val ds → NoMore es ds
  | [], [], _, _, _, _ => trivial
  | d :: ds, e :: es, hd, hl, h, hv => by
      have hl' : ds.length = es.length := by simpa using hl
      have hd' : Digits ds := fun x hx => hd x (by simp [hx])
      rw [val_cons, val_cons, hl'] at hv
      rcases h with h | ⟨rfl, h⟩
      · have h1 := val_lt hd'
        rw [hl'] at h1
        have h2 : (d + 1) * 10 ^ es.length ≤ e * 10 ^ es.length := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul] at h2
        omega
      · exact .inr ⟨rfl, no_more_back hd' hl' h (by omega)⟩

theorem no_greater_strict {ds es : List Nat} (hd : Digits ds) (h : NoGreater ds es)
    (hn : ¬ NoGreater es ds) : val ds < val es := by
  rcases h with ⟨hl, h0⟩ | ⟨hl, h⟩
  · cases es with
    | nil => simp at hl
    | cons e es =>
        have h1 := val_lt hd
        have h2 : 10 ^ ds.length ≤ 10 ^ es.length :=
          Nat.pow_le_pow_right (by omega) (by simpa using Nat.lt_succ_iff.1 hl)
        have h3 : 1 * 10 ^ es.length ≤ e * 10 ^ es.length :=
          Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 (by simpa using h0))
        rw [val_cons]
        omega
  · exact Nat.lt_of_not_le fun hv => hn (.inr ⟨hl.symm, no_more_back hd hl h hv⟩)

/-- `less`. -/
def Less (s t : Written) : Prop :=
  Under s t ∧ ¬ Under t s ∧ (s.minus = false ∨ t.minus = true ∨ ∃ d ds, s.digits = d :: ds ∧ d ≠ 0)

theorem less_sound {s t : Written} (h : Less s t) : s.num < t.num := by
  obtain ⟨h, hn, h0⟩ := h
  unfold Under at h hn
  unfold Written.num
  cases hs : s.minus <;> cases ht : t.minus <;> simp [hs, ht] at h hn h0 ⊢
  · exact no_greater_strict s.ok h hn
  · obtain ⟨d, ⟨ds, e⟩, hd⟩ := h0
    have h3 : 1 * 10 ^ ds.length ≤ d * 10 ^ ds.length := Nat.mul_le_mul_right _ (by omega)
    have h4 : 0 < 10 ^ ds.length := Nat.pow_pos (by omega)
    rw [e, val_cons]
    omega
  · exact no_greater_strict t.ok h hn

/-- Without the last part of `less`, `-0` would be less than `0`. -/
theorem minus_needed : ∃ s t : Written, Under s t ∧ ¬ Under t s ∧ s.num = t.num :=
  ⟨⟨true, [0], by simp [Digits]⟩, ⟨false, [0], by simp [Digits]⟩, by simp [Under],
    by simp [Under], by simp [Written.num, val]⟩

/-- 5 has fewer digits than 03, and is not the smaller. -/
theorem zero_needed : ∃ ds es, Digits ds ∧ Digits es ∧ ds.length < es.length ∧ val es < val ds :=
  ⟨[5], [0, 3], by simp [Digits], by simp [Digits], by simp, by simp [val]⟩

end Pia.Literals
