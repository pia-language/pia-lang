/-
A board of `Pia.Sync.Handover` (#81), whichever threads read and write what it
holds and however many they are: a use that changes the data comes before or after
each other use. This follows Desk.lean, and BoardCalls.lean checks the compiled
steps, those of tests/orders/board.pia.

A board has two turns. Word 2 says whose turn it is to read, and word 1 whose it is
to write. A reader counts word 2 up as it starts, so that the next number may read
beside it, and word 1 as it ends. A writer waits for word 1, which each smaller
number has then counted up, and counts up both as it ends.
-/
namespace Rc11
open Classical

/-- No more names than there are values for them. -/
theorem fits_in (f : Nat → Nat) (a b : Nat) (lt : ∀ i, i < a → f i < b)
    (one : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ b := by
  induction b generalizing a f with
  | zero => cases a with
    | zero => omega
    | succ a => exact absurd (lt 0 (by omega)) (by omega)
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a =>
      -- What has the value `b`, if anything does, gives its name to the last one.
      by_cases h : ∃ i, i < a ∧ f i = b
      · obtain ⟨i, hi, e⟩ := h
        have last : f a ≠ b := fun h => by have := one i a (by omega) (by omega) (by omega); omega
        have := ih (fun j => if j = i then f a else f j) a
          (fun j hj => by
            have := lt j (by omega); have := lt a (by omega)
            by_cases c : j = i
            · simp only [c, ite_true]; omega
            · have : f j ≠ b := fun h => c (one j i (by omega) (by omega) (by omega))
              simp only [c, ite_false]; omega)
          (fun j k hj hk h => by
            by_cases c : j = i <;> by_cases d : k = i
            · omega
            · simp only [c, d, ite_true, ite_false] at h
              have := one a k (by omega) (by omega) h; omega
            · simp only [c, d, ite_true, ite_false] at h
              have := one j a (by omega) (by omega) h; omega
            · simp only [c, d, ite_false] at h; exact one j k (by omega) (by omega) h)
        omega
      · have := ih f a
          (fun j hj => by
            have := lt j (by omega)
            have : f j ≠ b := fun e => h ⟨j, hj, e⟩
            omega)
          (fun j k hj hk => one j k (by omega) (by omega))
        omega

/-- So as many names as values use all of them. -/
theorem all_used (f : Nat → Nat) (n : Nat) (lt : ∀ i, i < n → f i < n)
    (one : ∀ i j, i < n → j < n → f i = f j → i = j) (m : Nat) (hm : m < n) :
    ∃ i, i < n ∧ f i = m := by
  apply Classical.byContradiction
  intro no
  have := fits_in (fun i => if i < n then f i else m) (n + 1) n
    (fun i _ => by by_cases c : i < n <;> simp [c, hm]; exact lt i c)
    (fun i j hi hj h => by
      by_cases c : i < n <;> by_cases d : j < n
      · simp only [c, d, ite_true] at h; exact one i j c d h
      · simp only [c, d, ite_true, ite_false] at h; exact absurd ⟨i, c, h⟩ no
      · simp only [c, d, ite_true, ite_false] at h; exact absurd ⟨j, d, h.symm⟩ no
      · omega)
  omega

/-- The steps of a run that matter. `gate k` is where the number `k` saw its turn:
in word 1 to write, in word 2 to read. `pass w k` is where it counted up the word
`w`: 2 as it lets the next one read, 1 as it is done. -/
structure Board (G : Graph) where
  Num : Type
  val : Num → Nat
  val_one : ∀ j k, val j = val k → j = k
  /-- Those who draw get the numbers in turn. -/
  below : ∀ k n, n < val k → ∃ j, val j = n
  writer : Num → Prop
  started : Num → Prop
  gate : Num → G.E
  gate_act : ∀ k, started k →
    G.act (gate k) = .load .acquire (if writer k then 1 else 2) (val k)
  passed : Nat → Num → Prop
  pass : Nat → Num → G.E
  pass_act : ∀ w k, passed w k → ∃ v, G.act (pass w k) = .swap .release w v (v + 1)
  pass_one : ∀ w j k, passed w j → passed w k → pass w j = pass w k → j = k
  pass_after : ∀ w k, passed w k → started k ∧ G.hb (gate k) (pass w k)
  pass_both : ∀ k, passed 1 k → passed 2 k ∧ G.hb (pass 2 k) (pass 1 k)
  only_passes : ∀ e w x, w = 1 ∨ w = 2 → (G.act e).writes = some (w, x) →
    e = G.first w ∨ ∃ k, passed w k ∧ e = pass w k
  use : Num → G.E → Prop
  use_after : ∀ k e, use k e → started k ∧ G.hb (gate k) e
  use_before : ∀ k e, use k e → passed 1 k → G.hb e (pass 1 k)
  write_before : ∀ k e, use k e → writer k → passed 2 k → G.hb e (pass 2 k)
  /-- Only who has the data to write changes it. -/
  read_only : ∀ k e, use k e → ¬ writer k → G.act e ≠ .use true

namespace Board
variable {G : Graph} (B : Board G)

/-- The writes of a turn give 0, 1, 2 and on, and each leads to the next. -/
theorem counts (w : Nat) (hw : w = 1 ∨ w = 2) (n : Nat) : ∀ e x, (G.act e).writes = some (w, x) →
    G.pos e = n → x = n ∧ ∀ i, i < n → ∃ k, B.passed w k ∧ G.pos (B.pass w k) = i + 1 ∧
      Leads G.act G.rf (B.pass w k) e := by
  induction n with
  | zero =>
    intro e x h p
    rcases B.only_passes e w x hw h with rfl | ⟨k, hk, rfl⟩
    · simp [G.first_act, Act.writes] at h; exact ⟨h.symm, fun i hi => by omega⟩
    · have ⟨v, a⟩ := B.pass_act w k hk
      have := G.atomic _ _ _ _ _ a; omega
  | succ n ih =>
    intro e x h p
    rcases B.only_passes e w x hw h with rfl | ⟨k, hk, rfl⟩
    · rw [G.pos_first] at p; omega
    · have ⟨v, a⟩ := B.pass_act w k hk
      have t := G.atomic _ _ _ _ _ a
      have r := G.rf_val (B.pass w k) (w, v) (by simp [a, Act.reads])
      have ⟨hv, l⟩ := ih _ _ r (by omega)
      rw [a] at h; simp [Act.writes] at h
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases c : i = n
      · exact ⟨k, hk, by omega, .self⟩
      · have ⟨j, hj, pj, lj⟩ := l i (by omega)
        exact ⟨j, hj, pj, .swap a lj⟩

/-- Who saw `n` at a gate comes after `n` that passed it. -/
theorem behind (k) (s : B.started k) : ∃ f : Nat → B.Num, ∀ i, i < B.val k →
    B.passed (if B.writer k then 1 else 2) (f i) ∧
    G.pos (B.pass (if B.writer k then 1 else 2) (f i)) = i + 1 ∧
    G.hb (B.pass (if B.writer k then 1 else 2) (f i)) (B.gate k) := by
  have a := B.gate_act k s
  generalize hw : (if B.writer k then 1 else 2) = w at a
  have hw : w = 1 ∨ w = 2 := by split at hw <;> omega
  have r := G.rf_val (B.gate k) (w, B.val k) (by simp [a, Act.reads])
  have ⟨hv, l⟩ := counts B w hw _ _ _ r rfl
  have : ∀ i, ∃ j, i < B.val k → B.passed w j ∧ G.pos (B.pass w j) = i + 1 ∧
      G.hb (B.pass w j) (B.gate k) := by
    intro i
    by_cases c : i < B.val k
    · have ⟨j, hj, pj, lj⟩ := l i (by omega)
      have ⟨v, aj⟩ := B.pass_act w j hj
      exact ⟨j, fun _ => ⟨hj, pj, G.sync _ _ (by simp [a, Act.acquires]) (by simp [aj, Act.releases]) lj⟩⟩
    · exact ⟨k, fun h => absurd h c⟩
  exact ⟨fun i => (this i).choose, fun i => (this i).choose_spec⟩

/-- And who saw `n` in a word passes it later than `n` others. -/
theorem late (k w) (s : B.passed w k) (hw : w = if B.writer k then 1 else 2) :
    B.val k < G.pos (B.pass w k) := by
  have ⟨st, h⟩ := B.pass_after w k s
  have a := B.gate_act k st
  rw [← hw] at a
  have hw : w = 1 ∨ w = 2 := by split at hw <;> omega
  have r := G.rf_val (B.gate k) (w, B.val k) (by simp [a, Act.reads])
  have ⟨v, p⟩ := B.pass_act w k s
  have := (counts B w hw _ _ _ r rfl).1
  have := G.read_write _ _ w _ _ (by rw [a]; rfl) (by rw [p]; rfl) h
  omega

theorem val_fits (f : Nat → B.Num) (n w) (h : ∀ i, i < n → G.pos (B.pass w (f i)) = i + 1) :
    ∀ i j, i < n → j < n → B.val (f i) = B.val (f j) → i = j := by
  intro i j hi hj e
  have := B.val_one _ _ e
  have a := h i hi; have b := h j hj
  rw [this] at a; omega

/-- Nobody lets the next one read before as many others did as its number says. -/
theorem late_read (k) (s : B.passed 2 k) : B.val k < G.pos (B.pass 2 k) := by
  by_cases c : B.writer k
  · have ⟨st, h⟩ := B.pass_after 2 k s
    have ⟨f, hf⟩ := behind B k st
    simp only [c, ite_true] at hf
    have ⟨u, pu⟩ := B.pass_act 2 k s
    have := fits_in (fun i => G.pos (B.pass 2 (f i)) - 1) (B.val k) (G.pos (B.pass 2 k) - 1)
      (fun i hi => by
        have ⟨p, _, g⟩ := hf i hi
        have ⟨p2, h2⟩ := B.pass_both _ p
        have ⟨v, pv⟩ := B.pass_act 2 _ p2
        have := G.write_write _ _ 2 _ _ (by rw [pv]; rfl) (by rw [pu]; rfl)
          (G.trans h2 (G.trans g h))
        have := G.atomic _ _ _ _ _ pv
        omega)
      (fun i j hi hj e => by
        have ⟨p, _, _⟩ := hf i hi; have ⟨q, _, _⟩ := hf j hj
        have ⟨v, pv⟩ := B.pass_act 2 _ (B.pass_both _ p).1
        have ⟨v', pv'⟩ := B.pass_act 2 _ (B.pass_both _ q).1
        have a := G.atomic _ _ _ _ _ pv; have b := G.atomic _ _ _ _ _ pv'
        have e := G.pos_inj _ _ 2 _ _ (by rw [pv]; rfl) (by rw [pv']; rfl) (by omega)
        have a := (hf i hi).2.1; have b := (hf j hj).2.1
        rw [B.pass_one 2 _ _ (B.pass_both _ p).1 (B.pass_both _ q).1 e] at a; omega)
    have := G.atomic _ _ _ _ _ pu
    omega
  · exact late B k 2 s (by simp [c])

/-- A reader starts after each smaller number let it. -/
theorem read_turn (k) (s : B.started k) (r : ¬ B.writer k) (j) (lt : B.val j < B.val k) :
    B.passed 2 j ∧ G.hb (B.pass 2 j) (B.gate k) := by
  have ⟨f, hf⟩ := behind B k s
  simp only [r, ite_false] at hf
  have ⟨i, hi, e⟩ := all_used (fun i => B.val (f i)) (B.val k)
    (fun i hi => by have ⟨p, q, _⟩ := hf i hi; have := late_read B _ p; omega)
    (val_fits B f _ 2 fun i hi => (hf i hi).2.1) _ lt
  have := B.val_one _ _ e
  subst this
  exact ⟨(hf i hi).1, (hf i hi).2.2⟩

/-- A writer starts after each smaller number is done. -/
theorem write_turn (k) (s : B.started k) (r : B.writer k) (j) (lt : B.val j < B.val k) :
    B.passed 1 j ∧ G.hb (B.pass 1 j) (B.gate k) := by
  have ⟨f, hf⟩ := behind B k s
  simp only [r, ite_true] at hf
  have ⟨i, hi, e⟩ := all_used (fun i => B.val (f i)) (B.val k)
    (fun i hi => by
      have ⟨p, q, g⟩ := hf i hi
      have ⟨st, h⟩ := B.pass_after 1 _ p
      show B.val (f i) < B.val k
      by_cases c : B.writer (f i)
      · have := late B _ 1 p (by simp [c]); omega
      · apply Classical.byContradiction
        intro ge
        by_cases e : B.val (f i) = B.val k
        · have := B.val_one _ _ e
          exact c (this ▸ r)
        · have ⟨pk, hk⟩ := read_turn B _ st c k (by omega)
          exact G.irrefl _ (G.trans (B.pass_after 2 k pk).2 (G.trans hk (G.trans h g))))
    (val_fits B f _ 1 fun i hi => (hf i hi).2.1) _ lt
  have := B.val_one _ _ e
  subst this
  exact ⟨(hf i hi).1, (hf i hi).2.2⟩

theorem ordered {j k a b} (ha : B.use j a) (hb : B.use k b) (w : B.writer j ∨ B.writer k)
    (lt : B.val j < B.val k) : G.hb a b := by
  have ⟨sk, hk⟩ := B.use_after k b hb
  by_cases c : B.writer k
  · have ⟨p, h⟩ := write_turn B k sk c j lt
    exact G.trans (B.use_before _ _ ha p) (G.trans h hk)
  · have ⟨p, h⟩ := read_turn B k sk c j lt
    exact G.trans (B.write_before _ _ ha (w.resolve_right c) p) (G.trans h hk)

/-- What two numbers do with the data comes one after the other, if one of them
writes. -/
theorem no_race {j k a b} (ha : B.use j a) (hb : B.use k b) (ne : j ≠ k)
    (w : B.writer j ∨ B.writer k) : G.hb a b ∨ G.hb b a := by
  rcases Nat.lt_trichotomy (B.val j) (B.val k) with h | h | h
  · exact .inl (ordered B ha hb w h)
  · exact absurd (B.val_one _ _ h) ne
  · exact .inr (ordered B hb ha w.symm h)

end Board
/-! The code -/

/-- What a call on a board does: `n` is the number it returns or is given. -/
inductive BoardOp
  | draw (n : Nat)
  | look
  | startRead (n : Nat)
  | endRead
  | startWrite (n : Nat)
  | endWrite (n : Nat)
deriving DecidableEq

/-- A step that counts up the word `w`. -/
def Act.countsUp (w : Nat) : Act → Prop
  | swap .release w' v u => w' = w ∧ u = v + 1
  | _ => False

instance (w : Nat) (a : Act) : Decidable (a.countsUp w) := by
  unfold Act.countsUp; split <;> infer_instance

theorem Act.countsUp_eq {w a} (h : Act.countsUp w a) : ∃ v, a = .swap .release w v (v + 1) := by
  unfold Act.countsUp at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl⟩
  · cases h

def BoardOp.fits : BoardOp → List Act → Prop
  | draw n, t => t = [.swap .relaxed 0 n (n + 1)]
  | look, t => ∀ i : Fin t.length, t[i].writes = none ∧ t[i].isUse = false
  | startRead n, t =>
      (∃ i j : Fin t.length, t[i] = .load .acquire 2 n ∧ i < j ∧ t[j].countsUp 2 ∧
        ∀ l : Fin t.length, t[l].writes ≠ none → l = j) ∧
      ∀ l : Fin t.length, t[l].isUse = false
  | endRead, t =>
      (∃ j : Fin t.length, t[j].countsUp 1 ∧ ∀ l : Fin t.length, t[l].writes ≠ none → l = j) ∧
      ∀ l : Fin t.length, t[l].isUse = false
  | startWrite n, t =>
      (∃ i : Fin t.length, t[i] = .load .acquire 1 n ∧
        ∀ l : Fin t.length, t[l].isUse = true → i < l) ∧
      ∀ l : Fin t.length, t[l].writes = none
  | endWrite _, t =>
      ∃ i j : Fin t.length, t[i].countsUp 2 ∧ t[j].countsUp 1 ∧ i < j ∧
        (∀ l : Fin t.length, t[l].isUse = true → l < i) ∧
        ∀ l : Fin t.length, t[l].writes ≠ none → l = i ∨ l = j

instance (o : BoardOp) (t : List Act) : Decidable (o.fits t) := by
  cases o <;> (simp only [BoardOp.fits]; infer_instance)

/-- A run of a program, by any number of threads, that uses a board only by its
functions. Numbers, pens and glasses are `@linear`, as in `Run`. `reads k` are what
the program does itself with the glass of `k`: it reads, and only as long as it
borrows the glass. -/
structure BoardRun (G : Graph) where
  Call : Type
  op : Call → BoardOp
  trace : Call → List Act
  fits : ∀ c, (op c).fits (trace c)
  ev : (c : Call) → Fin (trace c).length → G.E
  ev_act : ∀ c i, G.act (ev c i) = (trace c)[i]
  ev_one : ∀ c d i j, ev c i = ev d j → c = d
  po : ∀ c i j, i < j → G.hb (ev c i) (ev c j)
  words : ∀ e x, (G.act e).writes = some x → e = G.first x.1 ∨ ∃ c i, e = ev c i
  Num : Type
  val : Num → Nat
  draw : Num → Call
  draw_op : ∀ k, op (draw k) = .draw (val k)
  draw_one : ∀ j k, draw j = draw k → j = k
  draw_all : ∀ c n, op c = .draw n → ∃ k, c = draw k
  writer : Num → Prop
  started : Num → Prop
  start : Num → Call
  start_read : ∀ k, started k → ¬ writer k → op (start k) = .startRead (val k)
  start_write : ∀ k, started k → writer k → op (start k) = .startWrite (val k)
  read_all : ∀ c n, op c = .startRead n → ∃ k, started k ∧ ¬ writer k ∧ c = start k
  write_all : ∀ c n, op c = .startWrite n → ∃ k, started k ∧ writer k ∧ c = start k
  ended : Num → Prop
  stop : Num → Call
  stop_one : ∀ j k, ended j → ended k → stop j = stop k → j = k
  stop_read : ∀ k, ended k → ¬ writer k → op (stop k) = .endRead
  stop_write : ∀ k, ended k → writer k → op (stop k) = .endWrite (val k)
  end_read_all : ∀ c, op c = .endRead → ∃ k, ended k ∧ ¬ writer k ∧ c = stop k
  end_write_all : ∀ c n, op c = .endWrite n → ∃ k, ended k ∧ writer k ∧ c = stop k
  stop_after : ∀ k, ended k → started k ∧ ∀ i j, G.hb (ev (start k) i) (ev (stop k) j)
  reads : Num → G.E → Prop
  read_started : ∀ k e, reads k e → started k ∧ ¬ writer k ∧ G.act e = .use false ∧
    (∀ i, G.hb (ev (start k) i) e) ∧ (ended k → ∀ i, G.hb e (ev (stop k) i))
  uses : ∀ e, (G.act e).isUse = true → (∃ c i, e = ev c i) ∨ ∃ k, reads k e

namespace BoardRun
variable {G : Graph} (R : BoardRun G)

theorem draw_ev (k) : ∃ i, G.act (R.ev (R.draw k) i) = .swap .relaxed 0 (R.val k) (R.val k + 1) ∧
    ∀ j, j = i := by
  have f := R.fits (R.draw k)
  rw [R.draw_op] at f
  have f : R.trace (R.draw k) = _ := f
  have l : (R.trace (R.draw k)).length = 1 := by simp [f]
  refine ⟨⟨0, by omega⟩, by rw [R.ev_act]; simp [f], ?_⟩
  intro i; exact Fin.ext (by have := i.isLt; simp only; omega)

/-- Which call writes a word. -/
theorem writer_of (e x) (h : (G.act e).writes = some x) : e = G.first x.1 ∨
    (x.1 = 0 ∧ ∃ k i, e = R.ev (R.draw k) i) ∨
    (∃ k i, e = R.ev (R.start k) i ∧ R.started k ∧ ¬ R.writer k) ∨
    ∃ k i, e = R.ev (R.stop k) i ∧ R.ended k := by
  rcases R.words e x h with f | ⟨c, i, rfl⟩
  · exact .inl f
  have f := R.fits c
  have h' := h
  rw [R.ev_act] at h'
  cases o : R.op c with
  | draw n =>
    obtain ⟨k, rfl⟩ := R.draw_all c n o
    have ⟨j, a, one⟩ := R.draw_ev k
    rw [one i, a] at h
    simp only [Act.writes, Option.some.injEq] at h
    exact .inr (.inl ⟨by rw [← h], k, i, rfl⟩)
  | look => rw [o] at f; have := (f i).1; rw [this] at h'; cases h'
  | startRead n =>
    obtain ⟨k, s, w, rfl⟩ := R.read_all c n o
    exact .inr (.inr (.inl ⟨k, i, rfl, s, w⟩))
  | endRead =>
    obtain ⟨k, s, w, rfl⟩ := R.end_read_all c o
    exact .inr (.inr (.inr ⟨k, i, rfl, s⟩))
  | startWrite n => rw [o] at f; have := f.2 i; rw [this] at h'; cases h'
  | endWrite n =>
    obtain ⟨k, s, w, rfl⟩ := R.end_write_all c n o
    exact .inr (.inr (.inr ⟨k, i, rfl, s⟩))

/-- The steps of `k` that matter, where it made them. -/
structure Steps (k : R.Num) (g p2 p1 : G.E) : Prop where
  gate : R.started k → (∃ i, g = R.ev (R.start k) i) ∧
    G.act g = .load .acquire (if R.writer k then 1 else 2) (R.val k) ∧
    ∀ i, (G.act (R.ev (R.start k) i)).isUse = true → R.writer k ∧ G.hb g (R.ev (R.start k) i)
  read : R.started k → ¬ R.writer k → (∃ i, p2 = R.ev (R.start k) i) ∧
    (∃ v, G.act p2 = .swap .release 2 v (v + 1)) ∧ G.hb g p2 ∧
    ∀ i, (G.act (R.ev (R.start k) i)).writes ≠ none → R.ev (R.start k) i = p2
  done : R.ended k → (∃ i, p1 = R.ev (R.stop k) i) ∧
    (∃ v, G.act p1 = .swap .release 1 v (v + 1)) ∧
    ∀ i, (G.act (R.ev (R.stop k) i)).isUse = true → R.writer k ∧ G.hb (R.ev (R.stop k) i) p1
  read_done : R.ended k → ¬ R.writer k →
    ∀ i, (G.act (R.ev (R.stop k) i)).writes ≠ none → R.ev (R.stop k) i = p1
  write_done : R.ended k → R.writer k → (∃ i, p2 = R.ev (R.stop k) i) ∧
    (∃ v, G.act p2 = .swap .release 2 v (v + 1)) ∧ G.hb p2 p1 ∧
    (∀ i, (G.act (R.ev (R.stop k) i)).writes ≠ none → R.ev (R.stop k) i = p2 ∨ R.ev (R.stop k) i = p1) ∧
    ∀ i, (G.act (R.ev (R.stop k) i)).isUse = true → G.hb (R.ev (R.stop k) i) p2

theorem steps (k) : ∃ g p2 p1, R.Steps k g p2 p1 := by
  have e0 := G.first 0
  -- As the call of `start` and that of `stop` say, each if there is one.
  have a : ∃ g p2, (R.started k → (∃ i, g = R.ev (R.start k) i) ∧
      G.act g = .load .acquire (if R.writer k then 1 else 2) (R.val k) ∧
      ∀ i, (G.act (R.ev (R.start k) i)).isUse = true → R.writer k ∧ G.hb g (R.ev (R.start k) i)) ∧
      (R.started k → ¬ R.writer k → (∃ i, p2 = R.ev (R.start k) i) ∧
      (∃ v, G.act p2 = .swap .release 2 v (v + 1)) ∧ G.hb g p2 ∧
      ∀ i, (G.act (R.ev (R.start k) i)).writes ≠ none → R.ev (R.start k) i = p2) := by
    by_cases s : R.started k
    · have f := R.fits (R.start k)
      by_cases w : R.writer k
      · rw [R.start_write k s w] at f
        obtain ⟨⟨i, h, u⟩, _⟩ := f
        exact ⟨R.ev _ i, e0, fun _ => ⟨⟨i, rfl⟩, by rw [R.ev_act, h, ite_eq_left w],
          fun l hl => ⟨w, R.po _ _ _ (u l (by rwa [R.ev_act] at hl))⟩⟩, fun _ n => absurd w n⟩
      · rw [R.start_read k s w] at f
        obtain ⟨⟨i, j, h, lt, c, o⟩, u⟩ := f
        refine ⟨R.ev _ i, R.ev _ j, fun _ => ⟨⟨i, rfl⟩, by rw [R.ev_act, h, ite_eq_right w],
          fun l hl => ?_⟩, fun _ _ => ⟨⟨j, rfl⟩, ?_, R.po _ _ _ lt, fun l hl => ?_⟩⟩
        · have := u l; rw [R.ev_act, this] at hl; cases hl
        · rw [R.ev_act]; exact Act.countsUp_eq c
        · rw [o l (by rwa [R.ev_act] at hl)]
    · exact ⟨e0, e0, fun h => absurd h s, fun h => absurd h s⟩
  obtain ⟨g, r2, h1, h2⟩ := a
  by_cases s : R.ended k
  · have f := R.fits (R.stop k)
    by_cases w : R.writer k
    · rw [R.stop_write k s w] at f
      obtain ⟨i, j, c, d, lt, u, o⟩ := f
      refine ⟨g, R.ev _ i, R.ev _ j, h1, fun _ n => absurd w n, fun _ => ⟨⟨j, rfl⟩, ?_, fun l hl =>
        ⟨w, ?_⟩⟩, fun _ n => absurd w n, fun _ _ => ⟨⟨i, rfl⟩, ?_, R.po _ _ _ lt, fun l hl => ?_, fun l hl => ?_⟩⟩
      · rw [R.ev_act]; exact Act.countsUp_eq d
      · have := u l (by rwa [R.ev_act] at hl); exact R.po _ _ _ (by omega)
      · rw [R.ev_act]; exact Act.countsUp_eq c
      · rcases o l (by rwa [R.ev_act] at hl) with h | h
        · exact .inl (by rw [h])
        · exact .inr (by rw [h])
      · exact R.po _ _ _ (u l (by rwa [R.ev_act] at hl))
    · rw [R.stop_read k s w] at f
      obtain ⟨⟨j, c, o⟩, u⟩ := f
      refine ⟨g, r2, R.ev _ j, h1, h2, fun _ => ⟨⟨j, rfl⟩, ?_, fun l hl => ?_⟩, fun _ _ l hl => ?_,
        fun _ h => absurd h w⟩
      · rw [R.ev_act]; exact Act.countsUp_eq c
      · have := u l; rw [R.ev_act, this] at hl; cases hl
      · rw [o l (by rwa [R.ev_act] at hl)]
  · exact ⟨g, r2, e0, h1, h2, fun h => absurd h s, fun h => absurd h s, fun h => absurd h s⟩

/-- The numbers drawn are 0, 1, 2 and on. -/
theorem drawn (n : Nat) : ∀ e x, (G.act e).writes = some (0, x) → G.pos e = n →
    x = n ∧ ∀ i, i < n → ∃ k, R.val k = i := by
  obtain ⟨p, hp⟩ := axiomOfChoice R.steps
  obtain ⟨p2, hp⟩ := axiomOfChoice hp
  obtain ⟨p1, hp⟩ := axiomOfChoice hp
  induction n with
  | zero =>
    intro e x h p
    refine ⟨?_, fun i hi => by omega⟩
    have : e = G.first 0 := G.pos_inj _ _ 0 _ _ h (by rw [G.first_act]; rfl) (by rw [p, G.pos_first])
    rw [this, G.first_act] at h; simp [Act.writes] at h; exact h.symm
  | succ n ih =>
    intro e x h q
    rcases R.writer_of e _ h with rfl | ⟨_, k, i, rfl⟩ | ⟨k, i, rfl, s, w⟩ | ⟨k, i, rfl, s⟩
    · rw [G.pos_first] at q; omega
    · have ⟨j, a, one⟩ := R.draw_ev k
      rw [one i] at h q
      have t := G.atomic _ _ _ _ _ a
      have r := G.rf_val _ (0, R.val k) (by rw [a]; rfl)
      have ⟨v, l⟩ := ih _ _ r (by omega)
      rw [a] at h; simp [Act.writes] at h
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases c : i = n
      · exact ⟨k, by omega⟩
      · exact l i (by omega)
    · have ⟨_, ⟨v, a⟩, _, o⟩ := (hp k).read s w
      rw [o i (by rw [h]; simp), a] at h; simp [Act.writes] at h
    · by_cases w : R.writer k
      · have ⟨_, ⟨v, a⟩, _, o, _⟩ := (hp k).write_done s w
        have ⟨_, ⟨v', a'⟩, _⟩ := (hp k).done s
        rcases o i (by rw [h]; simp) with e | e
        · rw [e, a] at h; simp [Act.writes] at h
        · rw [e, a'] at h; simp [Act.writes] at h
      · have ⟨_, ⟨v, a⟩, _⟩ := (hp k).done s
        rw [(hp k).read_done s w i (by rw [h]; simp), a] at h; simp [Act.writes] at h

theorem draw_pos (k) : ∃ e, (∃ i, e = R.ev (R.draw k) i) ∧
    G.act e = .swap .relaxed 0 (R.val k) (R.val k + 1) ∧ G.pos e = R.val k + 1 := by
  have ⟨j, a, _⟩ := R.draw_ev k
  have := (R.drawn _ _ _ (by rw [a]; rfl) rfl).1
  exact ⟨_, ⟨j, rfl⟩, a, by omega⟩

theorem val_one (j k) (h : R.val j = R.val k) : j = k := by
  have ⟨e, ⟨i, x⟩, a, p⟩ := R.draw_pos j
  have ⟨e', ⟨i', x'⟩, a', p'⟩ := R.draw_pos k
  have := G.pos_inj _ _ 0 _ _ (by rw [a]; rfl) (by rw [a']; rfl) (by omega)
  subst x x'
  exact R.draw_one _ _ (R.ev_one _ _ _ _ this)

/-- Two calls of `start` with one number are one. -/
theorem start_one (j k) (sj : R.started j) (sk : R.started k) (h : R.start j = R.start k) : j = k := by
  apply R.val_one
  by_cases c : R.writer j <;> by_cases d : R.writer k
  · have a := R.start_write j sj c; rw [h, R.start_write k sk d] at a; exact (BoardOp.startWrite.inj a).symm
  · have a := R.start_write j sj c; rw [h, R.start_read k sk d] at a; cases a
  · have a := R.start_read j sj c; rw [h, R.start_write k sk d] at a; cases a
  · have a := R.start_read j sj c; rw [h, R.start_read k sk d] at a; exact (BoardOp.startRead.inj a).symm

/-- So the run has what `Board` asks for, and who uses the data has a number: who
reads does so with a glass, and who writes in a call. -/
theorem board : ∃ B : Board G, ∃ of : B.Num → R.Num, ∀ e, (G.act e).isUse = true →
    ∃ k, B.use k e ∧ (G.act e = .use false ∧ ¬ B.writer k ∨ B.writer k ∧ ∃ c i, e = R.ev c i ∧
      (c = R.start (of k) ∨ c = R.stop (of k) ∧ R.ended (of k))) := by
  obtain ⟨g, h⟩ := axiomOfChoice R.steps
  obtain ⟨p2, h⟩ := axiomOfChoice h
  obtain ⟨p1, h⟩ := axiomOfChoice h
  -- Where the pass over word 2 is.
  have at2 (k) (s : if R.writer k then R.ended k else R.started k) :
      (∃ v, G.act (p2 k) = .swap .release 2 v (v + 1)) ∧ R.started k ∧ G.hb (g k) (p2 k) := by
    by_cases w : R.writer k
    · simp only [w, ite_true] at s
      have ⟨sk, a⟩ := R.stop_after k s
      have ⟨⟨i, x⟩, v, _⟩ := (h k).write_done s w
      have ⟨⟨j, y⟩, _⟩ := (h k).gate sk
      exact ⟨v, sk, by rw [x, y]; exact a _ _⟩
    · simp only [w, ite_false] at s
      have ⟨_, v, b, _⟩ := (h k).read s w
      exact ⟨v, s, b⟩
  have at1 (k) (s : R.ended k) : R.started k ∧ G.hb (g k) (p1 k) := by
    have ⟨sk, a⟩ := R.stop_after k s
    have ⟨⟨i, x⟩, _⟩ := (h k).done s
    have ⟨⟨j, y⟩, _⟩ := (h k).gate sk
    exact ⟨sk, by rw [x, y]; exact a _ _⟩
  let use (k : R.Num) (e : G.E) : Prop := R.reads k e ∨
    R.writer k ∧ (G.act e).isUse = true ∧
      ((R.started k ∧ ∃ i, e = R.ev (R.start k) i) ∨ (R.ended k ∧ ∃ i, e = R.ev (R.stop k) i))
  refine ⟨{
    Num := R.Num
    val := R.val
    val_one := R.val_one
    below := fun k n lt => by
      have ⟨e, _, a, p⟩ := R.draw_pos k
      exact (R.drawn _ e _ (by rw [a]; rfl) rfl).2 n (by omega)
    writer := R.writer
    started := R.started
    gate := g
    gate_act := fun k s => ((h k).gate s).2.1
    passed := fun w k => (w = 1 ∧ R.ended k) ∨ (w = 2 ∧ if R.writer k then R.ended k else R.started k)
    pass := fun w k => if w = 1 then p1 k else p2 k
    pass_act := ?_
    pass_one := ?_
    pass_after := ?_
    pass_both := ?_
    only_passes := ?_
    use := use
    use_after := ?_
    use_before := ?_
    write_before := ?_
    read_only := ?_ }, id, ?_⟩
  · rintro w k (⟨rfl, s⟩ | ⟨rfl, s⟩)
    · exact ((h k).done s).2.1
    · exact (at2 k s).1
  · rintro w j k (⟨rfl, s⟩ | ⟨rfl, s⟩) (⟨e, t⟩ | ⟨e, t⟩) q
    · obtain ⟨⟨i, x⟩, _⟩ := (h j).done s
      obtain ⟨⟨i', x'⟩, _⟩ := (h k).done t
      simp only [ite_true, x, x'] at q
      exact R.stop_one _ _ s t (R.ev_one _ _ _ _ q)
    · cases e
    · cases e
    · have q : p2 j = p2 k := q
      by_cases c : R.writer j <;> by_cases d : R.writer k <;>
        simp only [c, d, ite_true, ite_false] at s t
      · obtain ⟨⟨i, x⟩, _⟩ := (h j).write_done s c
        obtain ⟨⟨i', x'⟩, _⟩ := (h k).write_done t d
        rw [x, x'] at q; exact R.stop_one _ _ s t (R.ev_one _ _ _ _ q)
      · obtain ⟨⟨i, x⟩, _⟩ := (h j).write_done s c
        obtain ⟨⟨i', x'⟩, _⟩ := (h k).read t d
        rw [x, x'] at q
        have a := R.stop_write j s c
        rw [R.ev_one _ _ _ _ q, R.start_read k t d] at a; cases a
      · obtain ⟨⟨i, x⟩, _⟩ := (h j).read s c
        obtain ⟨⟨i', x'⟩, _⟩ := (h k).write_done t d
        rw [x, x'] at q
        have a := R.stop_write k t d
        rw [← R.ev_one _ _ _ _ q, R.start_read j s c] at a; cases a
      · obtain ⟨⟨i, x⟩, _⟩ := (h j).read s c
        obtain ⟨⟨i', x'⟩, _⟩ := (h k).read t d
        rw [x, x'] at q; exact R.start_one _ _ s t (R.ev_one _ _ _ _ q)
  · rintro w k (⟨rfl, s⟩ | ⟨rfl, s⟩)
    · exact at1 k s
    · exact (at2 k s).2
  · rintro k (⟨_, s⟩ | ⟨e, _⟩)
    · have ⟨sk, a⟩ := R.stop_after k s
      by_cases w : R.writer k
      · exact ⟨.inr ⟨rfl, by simp only [w, ite_true]; exact s⟩, ((h k).write_done s w).2.2.1⟩
      · refine ⟨.inr ⟨rfl, by simp only [w, ite_false]; exact sk⟩, ?_⟩
        have ⟨⟨i, x⟩, _⟩ := (h k).read sk w
        have ⟨⟨j, y⟩, _⟩ := (h k).done s
        show G.hb (p2 k) (p1 k)
        rw [x, y]; exact a _ _
    · cases e
  · intro e w x hw q
    rcases R.writer_of e _ q with f | ⟨z, _⟩ | ⟨k, i, rfl, s, r⟩ | ⟨k, i, rfl, s⟩
    · exact .inl f
    · simp only at z; omega
    · have ⟨_, ⟨v, a⟩, _, o⟩ := (h k).read s r
      have o := o i (by rw [q]; simp)
      rw [o, a] at q; simp [Act.writes] at q
      obtain ⟨rfl, _⟩ := q
      exact .inr ⟨k, .inr ⟨rfl, by simp only [r, ite_false]; exact s⟩, o⟩
    · have ⟨_, ⟨v, a⟩, _⟩ := (h k).done s
      by_cases r : R.writer k
      · have ⟨_, ⟨v', a'⟩, _, o, _⟩ := (h k).write_done s r
        rcases o i (by rw [q]; simp) with o | o
        · rw [o, a'] at q; simp [Act.writes] at q
          obtain ⟨rfl, _⟩ := q
          exact .inr ⟨k, .inr ⟨rfl, by simp only [r, ite_true]; exact s⟩, o⟩
        · rw [o, a] at q; simp [Act.writes] at q
          obtain ⟨rfl, _⟩ := q
          exact .inr ⟨k, .inl ⟨rfl, s⟩, o⟩
      · have o := (h k).read_done s r i (by rw [q]; simp)
        rw [o, a] at q; simp [Act.writes] at q
        obtain ⟨rfl, _⟩ := q
        exact .inr ⟨k, .inl ⟨rfl, s⟩, o⟩
  · rintro k e (r | ⟨w, u, ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩⟩)
    · have ⟨s, _, _, a, _⟩ := R.read_started k e r
      have ⟨⟨i, x⟩, _⟩ := (h k).gate s
      exact ⟨s, by rw [x]; exact a i⟩
    · exact ⟨s, (((h k).gate s).2.2 i u).2⟩
    · have ⟨sk, a⟩ := R.stop_after k s
      have ⟨⟨j, x⟩, _⟩ := (h k).gate sk
      exact ⟨sk, by rw [x]; exact a _ _⟩
  · rintro k e u (⟨_, s⟩ | ⟨c, _⟩)
    · show G.hb e (p1 k)
      have ⟨⟨j, x⟩, _, o⟩ := (h k).done s
      rcases u with r | ⟨w, u, ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩⟩
      · rw [x]; exact (R.read_started k e r).2.2.2.2 s j
      · rw [x]; exact (R.stop_after k s).2 _ _
      · exact (o i u).2
    · cases c
  · rintro k e u w (⟨c, _⟩ | ⟨_, s⟩)
    · cases c
    · show G.hb e (p2 k)
      simp only [w, ite_true] at s
      have ⟨⟨j, x⟩, _, _, _, o⟩ := (h k).write_done s w
      rcases u with r | ⟨w, u, ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩⟩
      · exact absurd w (R.read_started k e r).2.1
      · rw [x]; exact (R.stop_after k s).2 _ _
      · exact o i u
  · rintro k e (r | ⟨w, _⟩) n
    · rw [(R.read_started k e r).2.2.1]; simp
    · exact absurd w n
  · intro e u
    rcases R.uses e u with ⟨c, i, rfl⟩ | ⟨k, r⟩
    · have f := R.fits c
      have u' := u
      rw [R.ev_act] at u'
      cases o : R.op c with
      | draw n =>
        obtain ⟨k, rfl⟩ := R.draw_all c n o
        have ⟨j, a, one⟩ := R.draw_ev k
        rw [one i, a] at u; cases u
      | look => rw [o] at f; have := (f i).2; rw [this] at u'; cases u'
      | startRead n => rw [o] at f; have := f.2 i; rw [this] at u'; cases u'
      | endRead => rw [o] at f; have := f.2 i; rw [this] at u'; cases u'
      | startWrite n =>
        obtain ⟨k, s, w, rfl⟩ := R.write_all c n o
        exact ⟨k, .inr ⟨w, u, .inl ⟨s, i, rfl⟩⟩, .inr ⟨w, _, i, rfl, .inl rfl⟩⟩
      | endWrite n =>
        obtain ⟨k, s, w, rfl⟩ := R.end_write_all c n o
        exact ⟨k, .inr ⟨w, u, .inr ⟨s, i, rfl⟩⟩, .inr ⟨w, _, i, rfl, .inr ⟨rfl, s⟩⟩⟩
    · have q := R.read_started k e r
      exact ⟨k, .inl r, .inl ⟨q.2.2.1, q.2.1⟩⟩

include R in
/-- Of two uses of what a board holds, one that changes it comes before or after the
other, whichever threads make them and however many there are. -/
theorem no_race {a b} (ha : (G.act a).isUse = true) (hb : (G.act b).isUse = true)
    (w : G.act a ≠ .use false ∨ G.act b ≠ .use false) : a = b ∨ G.hb a b ∨ G.hb b a := by
  obtain ⟨B, of, own⟩ := R.board
  obtain ⟨j, uj, cj⟩ := own a ha
  obtain ⟨k, uk, ck⟩ := own b hb
  by_cases e : j = k
  · subst e
    have in_call (c i i') : R.ev c i = R.ev c i' ∨ G.hb (R.ev c i) (R.ev c i') ∨ G.hb (R.ev c i') (R.ev c i) := by
      rcases Nat.lt_trichotomy i i' with h | h | h
      · exact .inr (.inl (R.po _ _ _ h))
      · exact .inl (by rw [Fin.ext h])
      · exact .inr (.inr (R.po _ _ _ h))
    rcases cj with ⟨x, n⟩ | ⟨n, c, i, rfl, hc⟩ <;> rcases ck with ⟨y, m⟩ | ⟨m, d, l, rfl, hd⟩
    · exact absurd y (w.resolve_left (fun n => n x))
    · exact absurd m n
    · exact absurd n m
    · rcases hc with rfl | ⟨rfl, s⟩ <;> rcases hd with rfl | ⟨rfl, t⟩
      · exact in_call _ _ _
      · exact .inr (.inl ((R.stop_after _ t).2 _ _))
      · exact .inr (.inr ((R.stop_after _ s).2 _ _))
      · exact in_call _ _ _
  · have wr : B.writer j ∨ B.writer k := by
      rcases cj with ⟨x, _⟩ | ⟨x, _⟩
      · rcases ck with ⟨y, _⟩ | ⟨y, _⟩
        · exact absurd y (w.resolve_left (fun n => n x))
        · exact .inr y
      · exact .inl x
    exact .inr (B.no_race uj uk e wr)

/-- One thread writes what a board holds, and then another reads it. -/
def writeThenRead : List (BoardOp × List Act) := [
  (.draw 0, [.swap .relaxed 0 0 1]),
  (.draw 1, [.swap .relaxed 0 1 2]),
  (.startWrite 0, [.load .acquire 1 0, .use false]),
  (.endWrite 0, [.use true, .swap .release 2 0 1, .swap .release 1 0 1]),
  (.startRead 1, [.load .acquire 2 1, .swap .release 2 1 2]),
  (.endRead, [.swap .release 1 1 2])]

/-- `BoardRun` allows a real run: Desk.lean says why that matters. -/
theorem possible : ∃ (G : Graph) (R : BoardRun G), ∃ j k, R.ended j ∧ R.ended k ∧
    R.writer j ∧ ¬ R.writer k := by
  have k : Coherent (writeThenRead.map Prod.snd).flatten := by decide
  have h : Laid (writeThenRead.map Prod.snd) := by decide
  refine ⟨Graph.ofList _ k, {
    Call := Fin (writeThenRead.map Prod.snd).length
    op := fun c => (writeThenRead.map Prod.fst)[c]
    trace := fun c => (writeThenRead.map Prod.snd)[c]
    fits := by decide
    ev := h.ev k, ev_act := h.ev_act k, ev_one := h.ev_one k, po := h.po k
    words := h.words k
    Num := Fin 2
    val := Fin.val
    draw := fun n => if n = 0 then (0 : Fin 6) else (1 : Fin 6)
    draw_op := by decide
    draw_one := by decide
    draw_all := ?_
    writer := fun n => n = 0
    started := fun _ => True
    start := fun n => if n = 0 then (2 : Fin 6) else (4 : Fin 6)
    start_read := by decide
    start_write := by decide
    read_all := ?_
    write_all := ?_
    ended := fun _ => True
    stop := fun n => if n = 0 then (3 : Fin 6) else (5 : Fin 6)
    stop_one := by decide
    stop_read := by decide
    stop_write := by decide
    end_read_all := by decide
    end_write_all := ?_
    stop_after := fun n _ => ⟨trivial, fun i j => h.calls k _ _ i j ?_⟩
    reads := fun _ _ => False
    read_started := fun _ _ r => r.elim
    uses := fun e u => .inl (h.uses k e u) },
    (0 : Fin 2), (1 : Fin 2), trivial, trivial, rfl, (by decide : ¬ (1 : Fin 2) = 0)⟩
  all_goals first
    | (intro c n; revert c; intro (c : Fin 6) e
       rcases c with ⟨_ | _ | _ | _ | _ | _ | c, l⟩ <;> first
         | cases e; done
         | exact ⟨0, rfl⟩
         | exact ⟨1, rfl⟩
         | exact ⟨0, trivial, rfl, rfl⟩
         | exact ⟨1, trivial, by decide, rfl⟩
         | omega)
    | (revert n; decide)

end BoardRun
end Rc11
open Rc11

#print axioms Rc11.BoardRun.no_race
#print axioms Rc11.BoardRun.possible
