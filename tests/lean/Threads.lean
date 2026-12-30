/-
A heap of each type on every thread (ADR 0132, section 7): why the facts
that `Pia.Mem.Heap` and `Pia.Mem.Cache` assume are sound for any number of
threads.

A thread's heap sees neither what the other threads hold nor what the
handles of a type do, so the code assumes:

* `lend`, through a handle: the block it just lent is in no handle's books
  (`fresh`);
* `hand_back`, on the thread whose heap lent the block: the block is live
  in that heap (`given_live`), neither on its list nor in the word of blocks
  it keeps (`given_lent`), and that heap is made (`given_made`);
* `fetch`: the blocks it finds in its inbox are live in its heap, are not
  in the word it keeps, and are there once each (`fetched`).

That a block of the list or of the word is live, and that the heap lends
each of them once, it proves (`placed` in Pia.Mem.Heap).

The model is of one type. A block is the slot of the thread whose heap
lends it and its number there, which is what a block's number says
(`Block`). What it takes from Pia's checks:

* A lease is `@linear @sealed`, so leases are counted (`leases`), and one
  comes only from a heap's `lend` (`lend`).
* Giving a lease back uses it up. The thread that lent it gives it to its
  own heap (`own`), and another puts it in the owner's inbox (`post`).
* Only the thread with slot s takes that inbox (`fetch`) and gives what was
  in it to its heap, one block at a time (`collect`). That a block a thread
  posts is there once for the owner, with all that was written to it, is
  the protocol of three writes, tests/memory/inbox.pia.
* A heap may take a word of blocks at once and lend from it (`carve`,
  `pick`). A block that goes from the word or the list to a caller, as in
  `from_word` and `remail`, is `pick` or `collect` and then `lend`.
* A handle has books of the blocks it took and has not given back
  (`books`), and gives back only those. A cache of boxes has no handle:
  `lend none` is its take.
* A thread that ends leaves its heaps, inbox and mail where they are, and
  the next thread with its slot goes on with them, so there is no step for
  either.
-/

namespace Threads

abbrev Block := Nat × Nat

structure World where
  /-- Slot s's heap is made. -/
  made : Nat → Bool
  /-- The blocks each heap has lent and not taken back. -/
  live : Block → Bool
  leases : Block → Nat
  inbox : Block → Nat
  mail : Block → Nat
  /-- The words of blocks the heaps keep. -/
  word : Block → Nat
  /-- Each handle's books, while it exists. -/
  books : Nat → Option (Block → Bool)
  /-- The next handle. -/
  next : Nat

def mark (s : Block → Bool) (b : Block) (v : Bool) : Block → Bool :=
  fun c => if c = b then v else s c

def put (f : Block → Nat) (b : Block) (n : Nat) : Block → Nat :=
  fun c => if c = b then n else f c

def setBooks (f : Nat → Option (Block → Bool)) (h : Nat) (v : Option (Block → Bool)) :
    Nat → Option (Block → Bool) :=
  fun x => if x = h then v else f x

/-- Every handle's books without block b. Only one has it (`apart`), the one
that gives it back, so this is that handle's own `give`. -/
def unbook (f : Nat → Option (Block → Bool)) (b : Block) : Nat → Option (Block → Bool) :=
  fun x => (f x).map (fun s => mark s b false)

def empty : World :=
  { made := fun _ => false, live := fun _ => false, leases := fun _ => 0,
    inbox := fun _ => 0, mail := fun _ => 0, word := fun _ => 0, books := fun _ => none, next := 0 }

inductive Step : World → World → Prop
  /-- `share`: a handle with no block. -/
  | share (w : World) :
      Step w { w with books := setBooks w.books w.next (some fun _ => false), next := w.next + 1 }
  /-- Thread s makes its heap. -/
  | make (w : World) (s : Nat) :
      Step w { w with made := fun x => if x = s then true else w.made x }
  /-- Thread b.1 takes a block, with no handle: a box. -/
  | box (w : World) (b : Block) :
      w.made b.1 = true → w.live b = false →
      Step w { w with live := mark w.live b true, leases := put w.leases b (w.leases b + 1) }
  /-- Thread b.1 takes a block through handle h. -/
  | lend (w : World) (h : Nat) (s : Block → Bool) (b : Block) :
      w.made b.1 = true → w.live b = false → w.books h = some s →
      Step w { w with live := mark w.live b true, leases := put w.leases b (w.leases b + 1),
                      books := setBooks w.books h (some (mark s b true)) }
  /-- A lease goes back on the thread whose heap lent it. -/
  | own (w : World) (b : Block) :
      0 < w.leases b →
      Step w { w with live := mark w.live b false, leases := put w.leases b (w.leases b - 1),
                      books := unbook w.books b }
  /-- A lease goes back on another thread. -/
  | post (w : World) (b : Block) :
      0 < w.leases b →
      Step w { w with leases := put w.leases b (w.leases b - 1),
                      inbox := put w.inbox b (w.inbox b + 1), books := unbook w.books b }
  /-- Thread s takes all of its inbox. -/
  | fetch (w : World) (s : Nat) :
      Step w { w with inbox := fun b => if b.1 = s then 0 else w.inbox b,
                      mail := fun b => if b.1 = s then w.mail b + w.inbox b else w.mail b }
  /-- Thread b.1 gives a block of its mail to its heap. -/
  | collect (w : World) (b : Block) :
      0 < w.mail b →
      Step w { w with live := mark w.live b false, mail := put w.mail b (w.mail b - 1) }
  /-- Thread b.1 takes a block for the word its heap keeps. -/
  | carve (w : World) (b : Block) :
      w.made b.1 = true → w.live b = false →
      Step w { w with live := mark w.live b true, word := put w.word b (w.word b + 1) }
  /-- A block leaves the word of thread b.1's heap. -/
  | pick (w : World) (b : Block) :
      0 < w.word b →
      Step w { w with live := mark w.live b false, word := put w.word b (w.word b - 1) }
  /-- The end of a handle. -/
  | close (w : World) (h : Nat) : Step w { w with books := setBooks w.books h none }

inductive Reach : World → Prop
  | empty : Reach empty
  | step (w w' : World) : Reach w → Step w w' → Reach w'

structure Inv (w : World) : Prop where
  /-- A live block is in one place: a lease, an inbox, an owner's mail or
  its word. -/
  one : ∀ b, w.leases b + w.inbox b + w.mail b + w.word b = if w.live b then 1 else 0
  /-- A booked block has its lease. -/
  booked : ∀ h s b, w.books h = some s → s b = true → w.leases b = 1
  /-- No block is in two handles' books. -/
  apart : ∀ h g s t b, h ≠ g → w.books h = some s → w.books g = some t →
    s b = true → t b = false
  /-- Handles are below `next`. -/
  below : ∀ h, w.books h ≠ none → h < w.next
  /-- A heap with a live block is made. -/
  made : ∀ b, w.live b = true → w.made b.1 = true

theorem unbooked (f : Nat → Option (Block → Bool)) (b : Block) (h : Nat) (s : Block → Bool)
    (hs : unbook f b h = some s) : ∃ t, f h = some t ∧ s = mark t b false := by
  simp only [unbook, Option.map_eq_some_iff] at hs
  obtain ⟨t, ht, e⟩ := hs
  exact ⟨t, ht, e.symm⟩

theorem marked_off {s : Block → Bool} {b c : Block} (h : mark s b false c = true) :
    c ≠ b ∧ s c = true := by
  unfold mark at h
  by_cases e : c = b
  · simp [e] at h
  · simp [e] at h; exact ⟨e, h⟩

theorem inv_empty : Inv empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [empty]

/-- What `own` and `post` do to the books. -/
theorem books_off (w : World) (hi : Inv w) (b : Block) :
    (∀ h s c, unbook w.books b h = some s → s c = true → c ≠ b ∧ w.leases c = 1) ∧
    (∀ h g s t c, h ≠ g → unbook w.books b h = some s → unbook w.books b g = some t →
      s c = true → t c = false) ∧
    (∀ h, unbook w.books b h ≠ none → h < w.next) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h s c hs hc
    obtain ⟨t, ht, e⟩ := unbooked _ _ _ _ hs
    subst e
    have := marked_off hc
    exact ⟨this.1, hi.booked h t c ht this.2⟩
  · intro h g s t c hg hs ht hc
    obtain ⟨s', hs', e⟩ := unbooked _ _ _ _ hs
    obtain ⟨t', ht', e'⟩ := unbooked _ _ _ _ ht
    subst e; subst e'
    have := marked_off hc
    have := hi.apart h g s' t' c hg hs' ht' this.2
    simp [mark, this]
  · intro h hh
    apply hi.below h
    intro e
    simp [unbook, e] at hh

theorem inv_step (w w' : World) (hi : Inv w) (st : Step w w') : Inv w' := by
  cases st with
  | share =>
    refine ⟨hi.one, ?_, ?_, ?_, hi.made⟩
    · intro h s b hs hb
      simp only [setBooks] at hs
      by_cases e : h = w.next
      · simp [e] at hs; subst hs; simp at hb
      · simp [e] at hs; exact hi.booked h s b hs hb
    · intro h g s t b hg hs ht hb
      simp only [setBooks] at hs ht
      by_cases e : h = w.next <;> by_cases f : g = w.next
      · exact absurd (e.trans f.symm) hg
      · simp [e] at hs; subst hs; simp at hb
      · simp [f] at ht; subst ht; rfl
      · simp [e] at hs; simp [f] at ht; exact hi.apart h g s t b hg hs ht hb
    · intro h hh
      simp only [setBooks] at hh ⊢
      by_cases e : h = w.next
      · omega
      · simp [e] at hh; have := hi.below h hh; omega
  | make s =>
    refine ⟨hi.one, hi.booked, hi.apart, hi.below, ?_⟩
    intro b hb
    have := hi.made b hb
    simp [this]
  | box b hm hl =>
    have none : w.leases b + w.inbox b + w.mail b + w.word b = 0 := by have := hi.one b; simpa [hl] using this
    refine ⟨?_, ?_, hi.apart, hi.below, ?_⟩
    · intro c
      simp only [put, mark]
      by_cases e : c = b
      · subst e; simp; omega
      · simp [e]; exact hi.one c
    · intro h s c hs hc
      have := hi.booked h s c hs hc
      simp only [put]
      by_cases e : c = b
      · subst e; omega
      · simp [e, this]
    · intro c hc
      simp only [mark] at hc
      by_cases e : c = b
      · subst e; exact hm
      · simp [e] at hc; exact hi.made c hc
  | lend h s b hm hl hs =>
    have none : w.leases b + w.inbox b + w.mail b + w.word b = 0 := by have := hi.one b; simpa [hl] using this
    have off : ∀ g t, w.books g = some t → t b = false := by
      intro g t ht
      cases q : t b
      · rfl
      · have := hi.booked g t b ht q; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c
      simp only [put, mark]
      by_cases e : c = b
      · subst e; simp; omega
      · simp [e]; exact hi.one c
    · intro g t c ht hc
      simp only [setBooks] at ht
      simp only [put]
      by_cases ec : c = b
      · subst ec; simp; omega
      · simp [ec]
        by_cases e : g = h
        · simp [e] at ht; subst ht
          simp [mark, ec] at hc
          exact hi.booked h s c hs hc
        · simp [e] at ht; exact hi.booked g t c ht hc
    · intro g g' t t' c hg ht ht' hc
      simp only [setBooks] at ht ht'
      by_cases e : g = h <;> by_cases f : g' = h
      · exact absurd (e.trans f.symm) hg
      · simp [e] at ht; subst ht; simp [f] at ht'
        by_cases ec : c = b
        · subst ec; exact off g' t' ht'
        · simp [mark, ec] at hc
          exact hi.apart h g' s t' c (by rw [← e]; exact hg) hs ht' hc
      · simp [e] at ht; simp [f] at ht'; subst ht'
        by_cases ec : c = b
        · subst ec; simp [off g t ht] at hc
        · simp [mark, ec]
          exact hi.apart g h t s c (by rw [← f]; exact hg) ht hs hc
      · simp [e] at ht; simp [f] at ht'; exact hi.apart g g' t t' c hg ht ht' hc
    · intro g hg
      simp only [setBooks] at hg
      by_cases e : g = h
      · subst e; exact hi.below g (by simp [hs])
      · simp [e] at hg; exact hi.below g hg
    · intro c hc
      simp only [mark] at hc
      by_cases e : c = b
      · subst e; exact hm
      · simp [e] at hc; exact hi.made c hc
  | own b hn =>
    have ⟨h1, h2, h3⟩ := books_off w hi b
    have o := hi.one b
    refine ⟨?_, ?_, h2, h3, ?_⟩
    · intro c
      simp only [put, mark]
      by_cases e : c = b
      · subst e; simp; split at o <;> omega
      · simp [e]; exact hi.one c
    · intro h s c hs hc
      have := h1 h s c hs hc
      simp [put, this.1, this.2]
    · intro c hc
      simp only [mark] at hc
      by_cases e : c = b
      · simp [e] at hc
      · simp [e] at hc; exact hi.made c hc
  | post b hn =>
    have ⟨h1, h2, h3⟩ := books_off w hi b
    have o := hi.one b
    refine ⟨?_, ?_, h2, h3, hi.made⟩
    · intro c
      simp only [put]
      by_cases e : c = b
      · subst e; simp; omega
      · simp [e]; exact hi.one c
    · intro h s c hs hc
      have := h1 h s c hs hc
      simp [put, this.1, this.2]
  | fetch s =>
    refine ⟨?_, hi.booked, hi.apart, hi.below, hi.made⟩
    intro c
    have o := hi.one c
    by_cases e : c.1 = s
    · simp only [e, if_true]; omega
    · simp only [e, if_false]; exact o
  | collect b hn =>
    have o := hi.one b
    refine ⟨?_, hi.booked, hi.apart, hi.below, ?_⟩
    · intro c
      simp only [put, mark]
      by_cases e : c = b
      · subst e; simp; split at o <;> omega
      · simp [e]; exact hi.one c
    · intro c hc
      simp only [mark] at hc
      by_cases e : c = b
      · simp [e] at hc
      · simp [e] at hc; exact hi.made c hc
  | carve b hm hl =>
    have none : w.leases b + w.inbox b + w.mail b + w.word b = 0 := by have := hi.one b; simpa [hl] using this
    refine ⟨?_, hi.booked, hi.apart, hi.below, ?_⟩
    · intro c
      simp only [put, mark]
      by_cases e : c = b
      · subst e; simp; omega
      · simp [e]; exact hi.one c
    · intro c hc
      simp only [mark] at hc
      by_cases e : c = b
      · subst e; exact hm
      · simp [e] at hc; exact hi.made c hc
  | pick b hn =>
    have o := hi.one b
    refine ⟨?_, hi.booked, hi.apart, hi.below, ?_⟩
    · intro c
      simp only [put, mark]
      by_cases e : c = b
      · subst e; simp; split at o <;> omega
      · simp [e]; exact hi.one c
    · intro c hc
      simp only [mark] at hc
      by_cases e : c = b
      · simp [e] at hc
      · simp [e] at hc; exact hi.made c hc
  | close h =>
    refine ⟨hi.one, ?_, ?_, ?_, hi.made⟩
    · intro g s b hs hb
      simp only [setBooks] at hs
      by_cases e : g = h
      · simp [e] at hs
      · simp [e] at hs; exact hi.booked g s b hs hb
    · intro g g' s t b hg hs ht hb
      simp only [setBooks] at hs ht
      by_cases e : g = h
      · simp [e] at hs
      · by_cases f : g' = h
        · simp [f] at ht
        · simp [e] at hs; simp [f] at ht; exact hi.apart g g' s t b hg hs ht hb
    · intro g hg
      simp only [setBooks] at hg
      by_cases e : g = h
      · simp [e] at hg
      · simp [e] at hg; exact hi.below g hg

theorem inv_reach (w : World) (r : Reach w) : Inv w := by
  induction r with
  | empty => exact inv_empty
  | step w w' _ st ih => exact inv_step w w' ih st

/-- What `Pia.Mem.Heap.global`'s takes assume: a block that was not live is
in no handle's books. -/
theorem fresh (w : World) (r : Reach w) (h : Nat) (s : Block → Bool) (b : Block)
    (hs : w.books h = some s) (hl : w.live b = false) : s b = false := by
  have hi := inv_reach w r
  cases q : s b
  · rfl
  · have := hi.booked h s b hs q
    have := hi.one b
    simp [hl] at this
    omega

/-- What `hand_back` assumes on the thread that lent the block. -/
theorem given_live (w : World) (r : Reach w) (b : Block) (hn : 0 < w.leases b) :
    w.live b = true := by
  have := (inv_reach w r).one b
  cases q : w.live b
  · simp [q] at this; omega
  · rfl

/-- A thread that has no heap of the type gives back only other threads'
blocks. -/
theorem given_made (w : World) (r : Reach w) (b : Block) (hn : 0 < w.leases b) :
    w.made b.1 = true :=
  (inv_reach w r).made b (given_live w r b hn)

/-- What `hand_back` assumes of where the block is not. -/
theorem given_lent (w : World) (r : Reach w) (b : Block) (hn : 0 < w.leases b) :
    w.mail b = 0 ∧ w.word b = 0 := by
  have := (inv_reach w r).one b
  split at this <;> omega

/-- What `fetch` assumes. -/
theorem fetched (w : World) (r : Reach w) (b : Block) (hn : 0 < w.inbox b) :
    w.live b = true ∧ w.word b = 0 ∧ w.inbox b = 1 := by
  have := (inv_reach w r).one b
  cases q : w.live b
  · simp [q] at this; omega
  · simp [q] at this; exact ⟨rfl, by omega, by omega⟩

/-- A block that waits in an inbox is nobody else's, so its thread may write
the chain in it. -/
theorem posted_alone (w : World) (r : Reach w) (b : Block) (hn : 0 < w.inbox b) :
    w.leases b = 0 ∧ w.mail b = 0 ∧ w.inbox b = 1 := by
  have := (inv_reach w r).one b
  split at this <;> omega

end Threads

#print axioms Threads.fresh
#print axioms Threads.given_live
#print axioms Threads.given_made
#print axioms Threads.given_lent
#print axioms Threads.fetched
#print axioms Threads.posted_alone
