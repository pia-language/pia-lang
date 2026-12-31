/-
What a slice has of the buffer that it is cut from, and what a call that is
given one leaves of the rest (tools/pia-check/Cuts.pia, ADR 0122).

Memory is a number for each place. A buffer is where it starts, and a slice of
it from lo up to hi starts lo places on. `shared_right` is that the slice has
the elements of the buffer from lo on, in any one state of memory. `rest_right`
is that a call leaves the elements outside the slice as they were, when what it
may write is in the slice, or in a buffer that shares no place with this one,
which is what `spared` asks of each operand. Goals take the arrays for what the
buffers have at each index in them, so the facts are asked only there.

`some_buffer` and `not_the_buffer` are why the rule for a constant that nobody
reads (Pia.Check.Views) is not enough for these: some array has the elements
that a fact names, whatever they are, but the buffer that a call wrote may not.
-/
namespace Pia.Cuts

/-- Memory, a buffer's start, and what it has at index i. -/
abbrev Memory := Nat → Int
def has (m : Memory) (at' i : Nat) : Int := m (at' + i)

/-- An array of a goal is what a buffer of n elements has. -/
def Is (a : Int → Int) (m : Memory) (at' n : Nat) : Prop :=
  ∀ i : Nat, i < n → a i = has m at' i

/-- `bounds`, as the terms have it, for an index of the slice. -/
def Within (lo hi r : Int) : Prop := 0 ≤ r ∧ r < hi + -lo
/-- And for one that is outside it. -/
def Outside (lo hi r : Int) : Prop := r < lo ∨ lo + (hi + -lo) ≤ r

theorem shared_right {m : Memory} {u n lo hi : Nat} {q a : Int → Int} (hn : hi ≤ n)
    (hv : Is q m (u + lo) (hi - lo)) (hu : Is a m u n) (r : Int) (hr : Within lo hi r) :
    q r = a (lo + r) := by
  obtain ⟨h0, h1⟩ := hr
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hi' : i < hi - lo := by omega
  have hq := hv i hi'
  have ha := hu (lo + i) (by omega)
  have e : ((lo + i : Nat) : Int) = (lo : Int) + (i : Int) := by omega
  rw [e] at ha
  rw [hq, ha]
  simp only [has, Nat.add_assoc]

/-- What a call may write: a place of the slice, or one that is not in the
buffer at all. -/
def Spared (u n lo hi : Nat) (p : Nat) : Prop :=
  (u + lo ≤ p ∧ p < u + hi) ∨ p < u ∨ u + n ≤ p

theorem rest_right {m m' : Memory} {u n lo hi : Nat} {q a : Int → Int}
    (hw : ∀ p, m' p ≠ m p → Spared u n lo hi p) (hq : Is q m' u n) (ha : Is a m u n)
    (r : Nat) (hr : r < n) (ho : Outside lo hi r) : q r = a r := by
  rw [hq r hr, ha r hr]
  simp only [has]
  apply Classical.byContradiction
  intro hne
  have := hw _ hne
  simp only [Spared, Outside] at *
  omega

/-- Each operand is spared, so all that the call may write is. -/
theorem spared_all {W : Nat → Prop} {ops : List (Nat → Prop)} {u n lo hi : Nat}
    (h : ∀ p, W p → ∃ o ∈ ops, o p) (hs : ∀ o ∈ ops, ∀ p, o p → Spared u n lo hi p) :
    ∀ p, W p → Spared u n lo hi p := by
  intro p hp
  obtain ⟨o, ho, hop⟩ := h p hp
  exact hs o ho p hop

/-- Another slice of a buffer that shares no place with this one is spared. -/
theorem spared_part {u n lo hi w k x y p : Nat} (h : w + k ≤ u ∨ u + n ≤ w) (hy : y ≤ k)
    (hp : w + x ≤ p ∧ p < w + y) : Spared u n lo hi p := by
  simp only [Spared]
  omega

/-- Some array is as any fact of this form says. -/
theorem some_buffer (a : Int → Int) (z : Int → Prop) : ∃ q : Int → Int, ∀ r, z r → q r = a r :=
  ⟨a, fun _ _ => rfl⟩

/-- But what the buffer has after a call need not be: here the call writes
cell 0, and the fact says that every cell is as it was. -/
theorem not_the_buffer : ∃ (m m' : Memory) (q a : Int → Int), Is q m' 0 1 ∧ Is a m 0 1 ∧ q 0 ≠ a 0 :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 0, fun _ _ => rfl, fun _ _ => rfl, by decide⟩

/-- The bounds are needed: past the slice's end its array says nothing. -/
theorem needs_end : ∃ (m : Memory) (q a : Int → Int),
    Is q m 0 1 ∧ Is a m 0 2 ∧ q 1 ≠ a 1 :=
  ⟨fun _ => 0, fun r => if r = 1 then 1 else 0, fun _ => 0,
    fun i hi => by have : i = 0 := by omega
                   subst this; rfl,
    fun _ _ => rfl, by decide⟩

end Pia.Cuts
