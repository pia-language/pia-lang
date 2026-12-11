/-
Handles on a type's default heap (ADR 0120, section 7): why the two facts
`Pia.Mem.Heap.global`'s functions assume are sound.

A container made without naming an allocator holds a `global t`, a handle
on t's default heap whose only field is spec-only: `heap`, the blocks this
handle took and has not given back. The heap itself is module state, so a
handle's `take` cannot see the other handles' books. It assumes:

* `fresh`: a block the heap just lent is in this handle's books as not
  live; and
* `held`: a block in this handle's books is live in the heap, which
  `give` needs.

Both rest on the protocol, modelled here for one type's default heap:

* A handle is `@linear @sealed`: only `share` makes one, it starts with no
  block, and no step copies it (`books` maps a handle to its books).
* A lease is `@linear`, so leases are counted (`leases`), and a lease of
  the default heap's owner comes only from a handle's `take` (`take`):
  Heap's own `take_default` and `give_default` are not exported, the
  static is Heap's alone, and SparseHash only takes apart leases of an
  allocator meeting `Lease`, which a handle does not (no `hold`).
* A handle's `give` needs the block in its books (Freeing's `requires
  live (blocks m) b.i`), and gives the lease back (`give`).
* `close` ends a handle; a lease it lent is never given back after that.
* `share` makes the heap if no handle has (`made`).

`take_fresh` and `give_held` are the two assumptions, and `made_of_handle`
is why a handle's functions may take the static's unmade branch as
unreachable.
-/

namespace Handles

structure World where
  made : Bool
  /-- The heap's live blocks. -/
  live : Nat → Bool
  /-- How many leases of each block of the heap exist. -/
  leases : Nat → Nat
  /-- Each handle's books, while it exists. -/
  books : Nat → Option (Nat → Bool)
  /-- The next handle `share` makes. -/
  next : Nat

def mark (s : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j = i then b else s j

def bump (f : Nat → Nat) (i : Nat) (d : Int) : Nat → Nat :=
  fun j => if j = i then ((f j : Int) + d).toNat else f j

def setBooks (f : Nat → Option (Nat → Bool)) (h : Nat) (v : Option (Nat → Bool)) :
    Nat → Option (Nat → Bool) :=
  fun x => if x = h then v else f x

def empty : World :=
  { made := false, live := fun _ => false, leases := fun _ => 0,
    books := fun _ => none, next := 0 }

inductive Step : World → World → Prop
  /-- `share`: makes the heap if need be, and a handle with no block. -/
  | share (w : World) :
      Step w { w with made := true, books := setBooks w.books w.next (some fun _ => false),
                      next := w.next + 1 }
  /-- A handle's `take`: a block that was not live is lent, and booked. -/
  | take (w : World) (h : Nat) (b : Nat → Bool) (i : Nat) :
      w.books h = some b → w.live i = false →
      Step w { w with live := mark w.live i true, leases := bump w.leases i 1,
                      books := setBooks w.books h (some (mark b i true)) }
  /-- A handle's `give`: a lease of a block in its books comes back. -/
  | give (w : World) (h : Nat) (b : Nat → Bool) (i : Nat) :
      w.books h = some b → b i = true → 0 < w.leases i →
      Step w { w with live := mark w.live i false, leases := bump w.leases i (-1),
                      books := setBooks w.books h (some (mark b i false)) }
  /-- A handle's `close`. -/
  | close (w : World) (h : Nat) : Step w { w with books := setBooks w.books h none }

inductive Reach : World → Prop
  | empty : Reach empty
  | step (w w' : World) : Reach w → Step w w' → Reach w'

structure Inv (w : World) : Prop where
  /-- A booked block has its one lease and is live. -/
  booked : ∀ h b i, w.books h = some b → b i = true → w.leases i = 1 ∧ w.live i = true
  /-- No block is in two handles' books. -/
  apart : ∀ h g b c i, h ≠ g → w.books h = some b → w.books g = some c →
    b i = true → c i = false
  /-- A block with a lease is live. -/
  lent : ∀ i, 0 < w.leases i → w.live i = true
  /-- Handles are below `next`. -/
  below : ∀ h, w.books h ≠ none → h < w.next
  /-- A handle means the heap is made. -/
  made : ∀ h, w.books h ≠ none → w.made = true

theorem inv_empty : Inv empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [empty]

theorem inv_step (w w' : World) (hi : Inv w) (st : Step w w') : Inv w' := by
  obtain ⟨booked, apart, lent, below, made⟩ := hi
  cases st with
  | share =>
    refine ⟨?_, ?_, lent, ?_, ?_⟩
    · intro h b i hb hi
      simp only [setBooks] at hb
      by_cases e : h = w.next
      · simp [e] at hb; subst hb; simp at hi
      · simp [e] at hb; exact booked h b i hb hi
    · intro h g b c i hg hb hc hi
      simp only [setBooks] at hb hc
      by_cases e : h = w.next <;> by_cases f : g = w.next
      · exact absurd (e.trans f.symm) hg
      · simp [e] at hb; subst hb; simp at hi
      · simp [f] at hc; subst hc; rfl
      · simp [e] at hb; simp [f] at hc; exact apart h g b c i hg hb hc hi
    · intro h hh
      simp only [setBooks] at hh ⊢
      by_cases e : h = w.next
      · omega
      · simp [e] at hh; have := below h hh; omega
    · intro _ _; rfl
  | take h b i hb hl =>
    -- `i` is in no handle's books: a booked block is live.
    have fresh : ∀ g c, w.books g = some c → c i = false := by
      intro g c hc
      cases q : c i
      · rfl
      · have := (booked g c i hc q).2; simp_all
    have noLease : w.leases i = 0 := by
      rcases Nat.eq_zero_or_pos (w.leases i) with z | p
      · exact z
      · have := lent i p; simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g c j hc hj
      simp only [setBooks] at hc
      by_cases e : g = h
      · simp [e] at hc; subst hc
        simp only [mark] at hj
        by_cases ej : j = i
        · subst ej; simp [bump, mark, noLease]
        · simp [ej] at hj
          have := booked h b j hb hj
          simp [bump, mark, ej, this]
      · simp [e] at hc
        have := booked g c j hc hj
        have ej : j ≠ i := by intro ej; subst ej; simp [fresh g c hc] at hj
        simp [bump, mark, ej, this]
    · intro g g' c c' j hg hc hc' hj
      simp only [setBooks] at hc hc'
      by_cases e : g = h <;> by_cases f : g' = h
      · exact absurd (e.trans f.symm) hg
      · simp [e] at hc; subst hc; simp [f] at hc'
        simp only [mark] at hj
        by_cases ej : j = i
        · subst ej; exact fresh g' c' hc'
        · simp [ej] at hj; exact apart h g' b c' j (by rw [← e]; exact hg) hb hc' hj
      · simp [e] at hc; simp [f] at hc'; subst hc'
        simp only [mark]
        by_cases ej : j = i
        · subst ej; simp [fresh g c hc] at hj
        · simp [ej]; exact apart g h c b j (by rw [← f]; exact hg) hc hb hj
      · simp [e] at hc; simp [f] at hc'; exact apart g g' c c' j hg hc hc' hj
    · intro j hj
      simp only [bump, mark] at hj ⊢
      by_cases ej : j = i
      · simp [ej]
      · simp [ej] at hj ⊢; exact lent j hj
    · intro g hg
      simp only [setBooks] at hg
      by_cases e : g = h
      · subst e; exact below g (by simp [hb])
      · simp [e] at hg; exact below g hg
    · intro _ _; exact made h (by simp [hb])
  | give h b i hb hi hn =>
    have one := (booked h b i hb hi).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g c j hc hj
      simp only [setBooks] at hc
      by_cases e : g = h
      · simp [e] at hc; subst hc
        simp only [mark] at hj
        by_cases ej : j = i
        · simp [ej] at hj
        · simp [ej] at hj
          have := booked h b j hb hj
          simp [bump, mark, ej, this]
      · simp [e] at hc
        have := booked g c j hc hj
        have ej : j ≠ i := by
          intro ej; subst ej
          have := apart h g b c j (fun x => e x.symm) hb hc hi; simp_all
        simp [bump, mark, ej, this]
    · intro g g' c c' j hg hc hc' hj
      simp only [setBooks] at hc hc'
      by_cases e : g = h <;> by_cases f : g' = h
      · exact absurd (e.trans f.symm) hg
      · simp [e] at hc; subst hc; simp [f] at hc'
        simp only [mark] at hj
        by_cases ej : j = i
        · simp [ej] at hj
        · simp [ej] at hj; exact apart h g' b c' j (by rw [← e]; exact hg) hb hc' hj
      · simp [e] at hc; simp [f] at hc'; subst hc'
        simp only [mark]
        by_cases ej : j = i
        · simp [ej]
        · simp [ej]; exact apart g h c b j (by rw [← f]; exact hg) hc hb hj
      · simp [e] at hc; simp [f] at hc'; exact apart g g' c c' j hg hc hc' hj
    · intro j hj
      simp only [bump, mark] at hj ⊢
      by_cases ej : j = i
      · subst ej; simp [one] at hj
      · simp [ej] at hj ⊢; exact lent j hj
    · intro g hg
      simp only [setBooks] at hg
      by_cases e : g = h
      · subst e; exact below g (by simp [hb])
      · simp [e] at hg; exact below g hg
    · intro _ _; exact made h (by simp [hb])
  | close h =>
    refine ⟨?_, ?_, lent, ?_, ?_⟩
    · intro g c j hc hj
      simp only [setBooks] at hc
      by_cases e : g = h
      · simp [e] at hc
      · simp [e] at hc; exact booked g c j hc hj
    · intro g g' c c' j hg hc hc' hj
      simp only [setBooks] at hc hc'
      by_cases e : g = h
      · simp [e] at hc
      · by_cases f : g' = h
        · simp [f] at hc'
        · simp [e] at hc; simp [f] at hc'; exact apart g g' c c' j hg hc hc' hj
    · intro g hg
      simp only [setBooks] at hg
      by_cases e : g = h
      · simp [e] at hg
      · simp [e] at hg; exact below g hg
    · intro g hg
      simp only [setBooks] at hg
      by_cases e : g = h
      · simp [e] at hg
      · simp [e] at hg; exact made g hg

theorem inv_reach (w : World) (r : Reach w) : Inv w := by
  induction r with
  | empty => exact inv_empty
  | step w w' _ st ih => exact inv_step w w' ih st

/-- `global`'s `take` assumes it: a block the heap may lend, one that is
not live, is in no handle's books. -/
theorem take_fresh (w : World) (r : Reach w) (h : Nat) (b : Nat → Bool) (i : Nat)
    (hb : w.books h = some b) (hl : w.live i = false) : b i = false := by
  have inv := inv_reach w r
  cases q : b i
  · rfl
  · have := (inv.booked h b i hb q).2; simp_all

/-- `global`'s `give` assumes it: a block in a handle's books is live. -/
theorem give_held (w : World) (r : Reach w) (h : Nat) (b : Nat → Bool) (i : Nat)
    (hb : w.books h = some b) (hi : b i = true) : w.live i = true :=
  ((inv_reach w r).booked h b i hb hi).2

/-- The static's unmade branch is unreachable from a handle's functions. -/
theorem made_of_handle (w : World) (r : Reach w) (h : Nat) (hh : w.books h ≠ none) :
    w.made = true :=
  (inv_reach w r).made h hh

end Handles

#print axioms Handles.take_fresh
#print axioms Handles.give_held
#print axioms Handles.made_of_handle
