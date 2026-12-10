/-
Leases as tokens (ADR 0120, step 9): why `Pia.Mem.Heap.hold` is sound.

`hold m b` is the one trusted fact under a box that shares a heap through
a cell: a lease of the heap's owner that exists names a live block of that
heap. This file models the protocol that makes it true and proves it.

What the model takes from Pia's checks:

* A lease is `@linear`: no step copies one, so leases are counted, not
  sets (`World.leases : Lease → Nat`).
* A lease is `@sealed`: only Pia.Mem.Pool, Slab, Heap and SparseHash make
  one, so the steps below are the only ways a lease comes to exist.
* A heap is `@linear @sealed` and `Heap.make` takes its owner from the
  counter `minted`, so two heaps never share an owner (`make`), and the
  owner is negative.
* Pools and slabs are copyable and their makers pick their ids, but
  `Pool.ok` and `Slab.shape` say the id is not negative, and their `take`
  and `give` need those, so a lease they lend or take back has an owner
  of at least 0 (`lend`, `back`). Copies of a pool may lend one block
  twice; nothing here is claimed about such leases.
* `Heap.take` lends a block that was not live (`take`), and `Heap.give`
  needs the block live (`give`).
* SparseHash takes a lease apart into its memory and a tag (`stash`) and
  rebuilds it only as the argument of `give`, for a block its own books
  prove live (`regive`). That it rebuilds no block it still holds a lease
  of (`w.leases l = 0`) is not checked by piac: it is trusted, as one of
  the four modules `lease` is sealed to.

`hold_sound`: in every world reachable from the empty one, a lease with a
negative owner whose heap is open names a live block of that heap.
-/

namespace Tokens

structure Lease where
  owner : Int
  i : Nat
deriving DecidableEq

structure World where
  heaps : Int → Option (Nat → Bool)
  leases : Lease → Nat
  minted : Nat

def add (f : Lease → Nat) (l : Lease) : Lease → Nat :=
  fun x => if x = l then f x + 1 else f x

def sub (f : Lease → Nat) (l : Lease) : Lease → Nat :=
  fun x => if x = l then f x - 1 else f x

def setHeap (h : Int → Option (Nat → Bool)) (o : Int) (v : Option (Nat → Bool)) :
    Int → Option (Nat → Bool) :=
  fun x => if x = o then v else h x

def mark (s : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j = i then b else s j

def empty : World := { heaps := fun _ => none, leases := fun _ => 0, minted := 0 }

inductive Step : World → World → Prop
  /-- `Heap.make`: a new heap, owner `-1 - minted`. -/
  | make (w : World) :
      Step w { w with heaps := setHeap w.heaps (-(w.minted : Int) - 1) (some fun _ => false),
                      minted := w.minted + 1 }
  /-- `Heap.close`: the heap is gone; its owner is never made again. -/
  | close (w : World) (o : Int) : Step w { w with heaps := setHeap w.heaps o none }
  /-- `Heap.take`: a block that was not live becomes live, and its lease exists. -/
  | take (w : World) (o : Int) (s : Nat → Bool) (i : Nat) :
      w.heaps o = some s → s i = false →
      Step w { w with heaps := setHeap w.heaps o (some (mark s i true)),
                      leases := add w.leases ⟨o, i⟩ }
  /-- `Heap.give`: a lease of a live block is given back, and the block is not live. -/
  | give (w : World) (s : Nat → Bool) (l : Lease) :
      0 < w.leases l → w.heaps l.owner = some s → s l.i = true →
      Step w { w with heaps := setHeap w.heaps l.owner (some (mark s l.i false)),
                      leases := sub w.leases l }
  /-- A pool or slab lends: any owner of at least 0, any block, any number of times. -/
  | lend (w : World) (l : Lease) : 0 ≤ l.owner → Step w { w with leases := add w.leases l }
  /-- A pool or slab takes a lease back. -/
  | back (w : World) (l : Lease) : 0 ≤ l.owner → 0 < w.leases l →
      Step w { w with leases := sub w.leases l }
  /-- SparseHash takes a lease apart: the lease is gone, the block stays live. -/
  | stash (w : World) (l : Lease) : 0 < w.leases l → Step w { w with leases := sub w.leases l }
  /-- SparseHash rebuilds a lease it took apart and gives it straight back. -/
  | regive (w : World) (s : Nat → Bool) (l : Lease) :
      w.leases l = 0 → w.heaps l.owner = some s → s l.i = true →
      Step w { w with heaps := setHeap w.heaps l.owner (some (mark s l.i false)) }

inductive Reach : World → Prop
  | empty : Reach empty
  | step (w w' : World) : Reach w → Step w w' → Reach w'

/-- What holds of every reachable world. -/
structure Inv (w : World) : Prop where
  /-- Open heaps have owners `make` has handed out. -/
  heaps_minted : ∀ o, w.heaps o ≠ none → o < 0 ∧ -(w.minted : Int) ≤ o
  /-- Leases with a negative owner have owners `make` has handed out. -/
  leases_minted : ∀ l, 0 < w.leases l → l.owner < 0 → -(w.minted : Int) ≤ l.owner
  /-- At most one lease of each block of a heap. -/
  one : ∀ l, l.owner < 0 → w.leases l ≤ 1
  /-- What `hold` says. -/
  live : ∀ l s, 0 < w.leases l → l.owner < 0 → w.heaps l.owner = some s → s l.i = true

theorem inv_empty : Inv empty := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [empty]

theorem inv_step (w w' : World) (h : Inv w) (st : Step w w') : Inv w' := by
  obtain ⟨hm, lm, one, live⟩ := h
  cases st with
  | make =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho
      simp only [setHeap] at ho
      by_cases e : o = -(w.minted : Int) - 1
      · subst e; simp; omega
      · simp [e] at ho; have := hm o ho; simp; omega
    · intro l hl hn; have := lm l hl hn; simp; omega
    · exact one
    · intro l s hl hn hs
      simp only [setHeap] at hs
      by_cases e : l.owner = -(w.minted : Int) - 1
      · have := lm l hl hn; omega
      · simp [e] at hs; exact live l s hl hn hs
  | close o =>
    refine ⟨?_, lm, one, ?_⟩
    · intro x hx
      simp only [setHeap] at hx
      by_cases e : x = o
      · simp [e] at hx
      · simp [e] at hx; exact hm x hx
    · intro l s hl hn hs
      simp only [setHeap] at hs
      by_cases e : l.owner = o
      · simp [e] at hs
      · simp [e] at hs; exact live l s hl hn hs
  | take o s i hs hi =>
    have ho : o < 0 ∧ -(w.minted : Int) ≤ o := hm o (by simp [hs])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [setHeap] at hx
      by_cases e : x = o
      · subst e; exact ho
      · simp [e] at hx; exact hm x hx
    · intro l hl hn
      simp only [add] at hl
      by_cases e : l = ⟨o, i⟩
      · subst e; exact ho.2
      · simp [e] at hl; exact lm l hl hn
    · intro l hn
      simp only [add]
      by_cases e : l = ⟨o, i⟩
      · subst e
        simp
        -- No lease of a block that is not live.
        have : ¬ 0 < w.leases ⟨o, i⟩ := fun p => by
          have := live ⟨o, i⟩ s p hn hs; simp_all
        omega
      · simp [e]; exact one l hn
    · intro l t hl hn ht
      simp only [add] at hl
      simp only [setHeap] at ht
      by_cases eo : l.owner = o
      · simp [eo] at ht; subst ht
        simp only [mark]
        by_cases ei : l.i = i
        · simp [ei]
        · simp [ei]
          have e : l ≠ ⟨o, i⟩ := fun p => ei (by rw [p])
          simp [e] at hl
          exact live l s hl hn (by rw [eo]; exact hs)
      · simp [eo] at ht
        have e : l ≠ ⟨o, i⟩ := fun p => eo (by rw [p])
        simp [e] at hl
        exact live l t hl hn ht
  | give s g hg hs hi =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [setHeap] at hx
      by_cases e : x = g.owner
      · subst e; exact hm _ (by simp [hs])
      · simp [e] at hx; exact hm x hx
    · intro l hl hn
      simp only [sub] at hl
      by_cases e : l = g
      · subst e; exact lm l hg hn
      · simp [e] at hl; exact lm l hl hn
    · intro l hn
      simp only [sub]
      by_cases e : l = g
      · subst e; have := one l hn; simp; omega
      · simp [e]; exact one l hn
    · intro l t hl hn ht
      simp only [sub] at hl
      simp only [setHeap] at ht
      by_cases el : l = g
      · subst el; have := one l hn; simp at hl; omega
      · simp [el] at hl
        by_cases eo : l.owner = g.owner
        · simp [eo] at ht; subst ht
          simp only [mark]
          by_cases ei : l.i = g.i
          · exact absurd (by cases l; cases g; simp_all) el
          · simp [ei]; exact live l s hl hn (by rw [eo]; exact hs)
        · simp [eo] at ht; exact live l t hl hn ht
  | lend l hp =>
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro x hx hn
      simp only [add] at hx
      by_cases e : x = l
      · subst e; omega
      · simp [e] at hx; exact lm x hx hn
    · intro x hn
      simp only [add]
      by_cases e : x = l
      · subst e; omega
      · simp [e]; exact one x hn
    · intro x t hx hn ht
      simp only [add] at hx
      by_cases e : x = l
      · subst e; omega
      · simp [e] at hx; exact live x t hx hn ht
  | back l hp hl =>
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro x hx hn
      simp only [sub] at hx
      by_cases e : x = l
      · subst e; omega
      · simp [e] at hx; exact lm x hx hn
    · intro x hn
      simp only [sub]
      by_cases e : x = l
      · subst e; omega
      · simp [e]; exact one x hn
    · intro x t hx hn ht
      simp only [sub] at hx
      by_cases e : x = l
      · subst e; omega
      · simp [e] at hx; exact live x t hx hn ht
  | stash l hl =>
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro x hx hn
      simp only [sub] at hx
      by_cases e : x = l
      · subst e; exact lm x hl hn
      · simp [e] at hx; exact lm x hx hn
    · intro x hn
      simp only [sub]
      by_cases e : x = l
      · subst e; have := one x hn; simp; omega
      · simp [e]; exact one x hn
    · intro x t hx hn ht
      simp only [sub] at hx
      by_cases e : x = l
      · subst e; exact live x t hl hn ht
      · simp [e] at hx; exact live x t hx hn ht
  | regive s g h0 hs hi =>
    refine ⟨?_, lm, one, ?_⟩
    · intro x hx
      simp only [setHeap] at hx
      by_cases e : x = g.owner
      · subst e; exact hm _ (by simp [hs])
      · simp [e] at hx; exact hm x hx
    · intro l t hl hn ht
      simp only [setHeap] at ht
      by_cases eo : l.owner = g.owner
      · simp [eo] at ht; subst ht
        simp only [mark]
        by_cases ei : l.i = g.i
        · have : l = g := by cases l; cases g; simp_all
          subst this; simp at hl; omega
        · simp [ei]; exact live l s hl hn (by rw [eo]; exact hs)
      · simp [eo] at ht; exact live l t hl hn ht

theorem inv_reach (w : World) (r : Reach w) : Inv w := by
  induction r with
  | empty => exact inv_empty
  | step w w' _ st ih => exact inv_step w w' ih st

/-- `Pia.Mem.Heap.hold`: a lease of an open heap's owner names a live block of it. -/
theorem hold_sound (w : World) (r : Reach w) (l : Lease) (s : Nat → Bool)
    (hl : 0 < w.leases l) (hs : w.heaps l.owner = some s) : s l.i = true := by
  have i := inv_reach w r
  have : l.owner < 0 := (i.heaps_minted l.owner (by simp [hs])).1
  exact i.live l s hl this hs

/-- Why pools and slabs stay out: two copies of one pool lend one block
twice, so giving one lease back leaves the other naming a block that is
not live. This is the world `hold` would be wrong in, and it is why only
the heap, sealed, linear and with fresh owners, meets `Lease`. -/
theorem copies_break : ∃ (l : Lease) (s : Nat → Bool), 2 ≤ (add (add (fun _ => 0) l) l) l ∧
    (mark s l.i false) l.i = false := by
  refine ⟨⟨0, 0⟩, fun _ => true, ?_, ?_⟩ <;> simp [add, mark]

end Tokens

#print axioms Tokens.hold_sound
#print axioms Tokens.copies_break
