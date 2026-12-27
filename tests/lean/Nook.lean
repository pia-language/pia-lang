/-
Data that the tasks of one thread share (#81): the rules under
lib/Pia/Task/Nook.pia, which channels and signals are built on.

A nook's memory has two words beside its data. The first says whether the data
is in, and how many read it; the second says how many hold the nook. Here is
each function of the module as one step on them. `holds`, `rights` and `glasses`
are the `@linear` values that the program has: holds on the nook, rights to put
its data back, and rights to read it where it is. The program has no other way to change
them, so a step that needs one is only taken with one. Tasks of one thread
change only where they wait, so no step is seen half done.

A step that the module answers by stopping the program is no step here: taking
data that is out or read, reading data that is out, and leaving last while it is
out or read.
-/

structure Nook where
  live : Bool      -- the memory is the nook's
  full : Bool      -- the first word: the data is in
  readers : Nat    -- and how many read it
  count : Nat      -- the second word
  holds : Nat
  rights : Nat
  glasses : Nat

def Nook.fresh : Nook := ⟨true, true, 0, 1, 1, 0, 0⟩

inductive Step : Nook → Nook → Prop
  | share (s : Nook) : 0 < s.holds →
      Step s { s with count := s.count + 1, holds := s.holds + 1 }
  | take (s : Nook) : 0 < s.holds → s.full = true → s.readers = 0 →
      Step s { s with full := false, rights := s.rights + 1 }
  | put (s : Nook) : 0 < s.holds → 0 < s.rights → s.full = false →
      Step s { s with full := true, rights := s.rights - 1 }
  | start_read (s : Nook) : 0 < s.holds → s.full = true →
      Step s { s with readers := s.readers + 1, glasses := s.glasses + 1 }
  | end_read (s : Nook) : 0 < s.holds → 0 < s.glasses → s.full = true →
      Step s { s with readers := s.readers - 1, glasses := s.glasses - 1 }
  | leave (s : Nook) : 0 < s.holds → 0 < s.count - 1 →
      Step s { s with count := s.count - 1, holds := s.holds - 1 }
  | last (s : Nook) : 0 < s.holds → s.count - 1 = 0 → s.full = true →
      s.readers = 0 →
      Step s ⟨false, false, 0, 0, s.holds - 1, s.rights, s.glasses⟩

inductive Reached : Nook → Prop
  | start : Reached Nook.fresh
  | step {s t : Nook} : Reached s → Step s t → Reached t

/-- The count is how many hold the nook, a right is out while the data is, and
the readers are the glasses, of which there are none while the data is out. -/
def Kept (s : Nook) : Prop :=
  s.count = s.holds ∧ (s.live = true ↔ 0 < s.holds) ∧
  s.rights = (if s.live = true ∧ s.full = false then 1 else 0) ∧
  s.readers = s.glasses ∧ (0 < s.glasses → s.live = true ∧ s.full = true)

theorem kept {s : Nook} (h : Reached s) : Kept s := by
  induction h with
  | start => simp [Kept, Nook.fresh]
  | step _ st ih =>
    obtain ⟨hc, hl, hr, hg, hf⟩ := ih
    cases st with
    | share h0 =>
      exact ⟨by simp [hc], by simp [hl.mpr h0], by simpa using hr, hg, hf⟩
    | take h0 h1 h2 =>
      refine ⟨hc, hl, ?_, hg, ?_⟩
      · simp [hl.mpr h0, h1] at hr ⊢; omega
      · intro g; have : 0 < _ := g; simp only at this; omega
    | put h0 h1 h2 =>
      refine ⟨hc, hl, ?_, hg, fun _ => ⟨hl.mpr h0, rfl⟩⟩
      simp [hl.mpr h0, h2] at hr ⊢; omega
    | start_read h0 h1 =>
      exact ⟨hc, hl, hr, by simp [hg], fun _ => ⟨hl.mpr h0, h1⟩⟩
    | end_read h0 h1 h2 =>
      exact ⟨hc, hl, hr, by simp [hg], fun _ => ⟨hl.mpr h0, h2⟩⟩
    | leave h0 h1 =>
      have : 0 < _ - 1 := hc ▸ h1
      exact ⟨by simp [hc], by simp [hl.mpr h0]; omega, by simpa using hr, hg, hf⟩
    | last h0 h1 h2 h3 =>
      refine ⟨by simp; omega, by simp; omega, ?_, by simp; omega, ?_⟩
      · simp [h2] at hr ⊢; exact hr
      · intro g; have : 0 < _ := g; simp only at this; omega

/-- Whoever has a hold reads memory that is still the nook's. -/
theorem memory_lives {s : Nook} (h : Reached s) (one : 0 < s.holds) :
    s.live = true := (kept h).2.1.mpr one

/-- One taker at a time has the data, only while it is out, and then nobody
reads it. -/
theorem one_taker {s : Nook} (h : Reached s) :
    s.rights ≤ 1 ∧ (0 < s.rights → s.full = false ∧ s.glasses = 0) := by
  obtain ⟨_, _, hr, _, hf⟩ := kept h
  split at hr <;> rename_i c
  · refine ⟨by omega, fun _ => ⟨c.2, ?_⟩⟩
    rcases Nat.eq_zero_or_pos s.glasses with g | g
    · exact g
    · simp [c.2] at hf; exact hf
  · exact ⟨by omega, fun h => by omega⟩

/-- Whoever reads the data reads what is there, and nobody has it out. -/
theorem reading {s : Nook} (h : Reached s) (one : 0 < s.glasses) :
    s.live = true ∧ s.full = true ∧ s.rights = 0 := by
  obtain ⟨_, _, hr, _, hf⟩ := kept h
  have ⟨l, f⟩ := hf one
  exact ⟨l, f, by simpa [l, f] using hr⟩

/-- When the memory goes back, nobody has a hold on it or a right to read it or
to put something there, so none is left for a later nook at the same address. -/
theorem nothing_left {s : Nook} (h : Reached s) (gone : s.live = false) :
    s.holds = 0 ∧ s.rights = 0 ∧ s.glasses = 0 := by
  obtain ⟨_, hl, hr, _, hf⟩ := kept h
  refine ⟨?_, by simpa [gone] using hr, ?_⟩
  · rcases Nat.eq_zero_or_pos s.holds with h0 | h0
    · exact h0
    · simp [hl.mpr h0] at gone
  · rcases Nat.eq_zero_or_pos s.glasses with g | g
    · exact g
    · simp [(hf g).1] at gone

/-- Whoever has the right to put the data back can. -/
theorem can_put {s : Nook} (h : Reached s) (one : 0 < s.rights)
    (hold : 0 < s.holds) : ∃ t, Step s t ∧ t.full = true :=
  ⟨_, Step.put s hold one ((one_taker h).2 one).1, rfl⟩

/-- A program that gives every right back before it leaves never finds itself
last with the data out or read: the one who leaves last gets it. -/
theorem last_gets_it {s : Nook} (h : Reached s) (hold : s.holds = 1)
    (back : s.rights = 0) (dark : s.glasses = 0) :
    s.full = true ∧ s.readers = 0 := by
  obtain ⟨_, hl, hr, hg, _⟩ := kept h
  have l := hl.mpr (by omega)
  refine ⟨?_, by omega⟩
  cases hf : s.full with
  | true => rfl
  | false => simp [l, hf] at hr; omega
