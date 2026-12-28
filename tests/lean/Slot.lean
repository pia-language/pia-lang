/-
A slot of `Pia.Sync.Handover` (#81), whichever threads take from it and however
many they are: no two of them race for what it holds. This follows Desk.lean, and
SlotCalls.lean checks the compiled steps, those of tests/orders/slot.pia.

A slot's word is 1 while it is empty. Who swaps a 1 in and gets a 0 has the data.
-/
namespace Rc11

/-- The steps of a run that matter: `took k` found the slot full, and `gave k`
filled it again. -/
structure Slot (G : Graph) where
  Num : Type
  took : Num → G.E
  took_one : ∀ j k, took j = took k → j = k
  took_act : ∀ k, G.act (took k) = .swap .acquire 0 0 1
  ended : Num → Prop
  gave : Num → G.E
  gave_act : ∀ k, ended k → G.act (gave k) = .store .release 0 0
  gave_after : ∀ k, ended k → G.hb (took k) (gave k)
  /-- Nothing else fills it. -/
  only_gives : ∀ e, (G.act e).writes = some (0, 0) → e = G.first 0 ∨ ∃ k, ended k ∧ e = gave k
  use : Num → G.E → Prop
  use_after : ∀ k e, use k e → G.hb (took k) e
  use_before : ∀ k e, use k e → ended k → G.hb e (gave k)

namespace Slot
variable {G : Graph} (S : Slot G)

/-- Who takes the data does so after each that took it before gave it back. -/
theorem chain (n : Nat) : ∀ j k, G.pos (S.took k) ≤ n → G.pos (S.took j) < G.pos (S.took k) →
    S.ended j ∧ G.hb (S.gave j) (S.took k) := by
  induction n with
  | zero => intro j k h l; omega
  | succ n ih =>
    intro j k h l
    have a := S.took_act k
    have p := G.atomic _ _ _ _ _ a
    have pj := G.atomic _ _ _ _ _ (S.took_act j)
    rcases S.only_gives _ (G.rf_val _ (0, 0) (by rw [a]; rfl)) with f | ⟨m, e, f⟩
    · rw [f, G.pos_first] at p; omega
    · have g := S.gave_act m e
      have s := G.sync (S.took k) (S.gave m) (by simp [a, Act.acquires]) (by simp [g, Act.releases])
        (by rw [f]; exact .self)
      have b := G.write_write _ _ 0 _ _ (by rw [S.took_act]; rfl) (by rw [g]; rfl) (S.gave_after m e)
      rw [f] at p
      rcases Nat.lt_trichotomy (G.pos (S.took j)) (G.pos (S.took m)) with c | c | c
      · have ⟨ej, h1⟩ := ih j m (by omega) c
        exact ⟨ej, G.trans h1 (G.trans (S.gave_after m e) s)⟩
      · have := S.took_one _ _ (G.pos_inj _ _ 0 _ _ (by rw [S.took_act]; rfl) (by rw [S.took_act]; rfl) c)
        subst this
        exact ⟨e, s⟩
      · have ⟨_, h1⟩ := ih m j (by omega) c
        have := G.write_write _ _ 0 _ _ (by rw [g]; rfl) (by rw [S.took_act]; rfl) h1
        omega

theorem no_race {j k a b} (ha : S.use j a) (hb : S.use k b) (ne : j ≠ k) :
    G.hb a b ∨ G.hb b a := by
  have go {j k a b} (ha : S.use j a) (hb : S.use k b) (l : G.pos (S.took j) < G.pos (S.took k)) :
      G.hb a b := by
    have ⟨e, h⟩ := S.chain _ j k (Nat.le_refl _) l
    exact G.trans (S.use_before _ _ ha e) (G.trans h (S.use_after _ _ hb))
  rcases Nat.lt_trichotomy (G.pos (S.took j)) (G.pos (S.took k)) with h | h | h
  · exact .inl (go ha hb h)
  · exact absurd (S.took_one _ _ (G.pos_inj _ _ 0 _ _ (by rw [S.took_act]; rfl)
      (by rw [S.took_act]; rfl) h)) ne
  · exact .inr (go hb ha h)

end Slot

/-! The code -/

inductive SlotOp | take | put
deriving DecidableEq

/-- While it waits, `take` may swap a 1 for a 1. -/
def SlotOp.fits : SlotOp → List Act → Prop
  | take, t =>
      ∃ i : Fin t.length, t[i] = .swap .acquire 0 0 1 ∧
        (∀ j : Fin t.length, t[j].isUse = true → i < j) ∧
        ∀ j : Fin t.length, t[j].writes ≠ none → j = i ∨ t[j].writes = some (0, 1)
  | put, t =>
      ∃ i : Fin t.length, t[i] = .store .release 0 0 ∧
        (∀ j : Fin t.length, t[j].isUse = true → j < i) ∧
        ∀ j : Fin t.length, t[j].writes ≠ none → j = i

instance (o : SlotOp) (t : List Act) : Decidable (o.fits t) := by
  cases o <;> (simp only [SlotOp.fits]; infer_instance)

/-- A run of a program, by any number of threads, that uses a slot only by its
functions. A gap is `@linear`: each that a call of `take` returned is given to one
`put` at most. -/
structure SlotRun (G : Graph) where
  Call : Type
  op : Call → SlotOp
  trace : Call → List Act
  fits : ∀ c, (op c).fits (trace c)
  ev : (c : Call) → Fin (trace c).length → G.E
  ev_act : ∀ c i, G.act (ev c i) = (trace c)[i]
  ev_one : ∀ c d i j, ev c i = ev d j → c = d
  po : ∀ c i j, i < j → G.hb (ev c i) (ev c j)
  words : ∀ e x, (G.act e).writes = some x → e = G.first x.1 ∨ ∃ c i, e = ev c i
  uses : ∀ e, (G.act e).isUse = true → ∃ c i, e = ev c i
  Num : Type
  take : Num → Call
  take_op : ∀ k, op (take k) = .take
  take_one : ∀ j k, take j = take k → j = k
  take_all : ∀ c, op c = .take → ∃ k, c = take k
  ended : Num → Prop
  put : Num → Call
  put_op : ∀ k, ended k → op (put k) = .put
  put_all : ∀ c, op c = .put → ∃ k, ended k ∧ c = put k
  put_after : ∀ k, ended k → ∀ i j, G.hb (ev (take k) i) (ev (put k) j)

namespace SlotRun
open Classical
variable {G : Graph} (R : SlotRun G)

theorem steps (k) : ∃ t p : G.E, ((∃ i, t = R.ev (R.take k) i) ∧ G.act t = .swap .acquire 0 0 1 ∧
      (∀ j, (G.act (R.ev (R.take k) j)).isUse = true → G.hb t (R.ev (R.take k) j)) ∧
      ∀ j, (G.act (R.ev (R.take k) j)).writes ≠ some (0, 0)) ∧
    (R.ended k → (∃ i, p = R.ev (R.put k) i) ∧ G.act p = .store .release 0 0 ∧
      (∀ j, (G.act (R.ev (R.put k) j)).isUse = true → G.hb (R.ev (R.put k) j) p) ∧
      ∀ j, (G.act (R.ev (R.put k) j)).writes ≠ none → R.ev (R.put k) j = p) := by
  have f := R.fits (R.take k)
  rw [R.take_op] at f
  obtain ⟨i, h, u, w⟩ := f
  have a : (∃ l, R.ev (R.take k) i = R.ev (R.take k) l) ∧ G.act (R.ev (R.take k) i) = .swap .acquire 0 0 1 ∧
      (∀ j, (G.act (R.ev (R.take k) j)).isUse = true → G.hb (R.ev (R.take k) i) (R.ev (R.take k) j)) ∧
      ∀ j, (G.act (R.ev (R.take k) j)).writes ≠ some (0, 0) := by
    refine ⟨⟨i, rfl⟩, by rw [R.ev_act, h], fun j hj => R.po _ _ _ (u j (by rwa [R.ev_act] at hj)), fun j hj => ?_⟩
    rw [R.ev_act] at hj
    rcases w j (by rw [hj]; simp) with e | e
    · rw [e, h] at hj; simp [Act.writes] at hj
    · rw [e] at hj; simp at hj
  by_cases s : R.ended k
  · have f := R.fits (R.put k)
    rw [R.put_op k s] at f
    obtain ⟨l, h, u, w⟩ := f
    exact ⟨_, R.ev _ l, a, fun _ => ⟨⟨l, rfl⟩, by rw [R.ev_act, h],
      fun j hj => R.po _ _ _ (u j (by rwa [R.ev_act] at hj)),
      fun j hj => by rw [w j (by rwa [R.ev_act] at hj)]⟩⟩
  · exact ⟨_, G.first 0, a, fun h => absurd h s⟩

include R in
/-- Any two uses of what a slot holds come one after the other, whichever threads
make them and however many there are. -/
theorem no_race {a b} (ha : (G.act a).isUse = true) (hb : (G.act b).isUse = true) :
    a = b ∨ G.hb a b ∨ G.hb b a := by
  obtain ⟨t, h⟩ := axiomOfChoice R.steps
  obtain ⟨p, h⟩ := axiomOfChoice h
  let S : Slot G := {
    Num := R.Num
    took := t
    took_one := fun j k e => by
      obtain ⟨i, x⟩ := (h j).1.1
      obtain ⟨i', x'⟩ := (h k).1.1
      rw [x, x'] at e; exact R.take_one _ _ (R.ev_one _ _ _ _ e)
    took_act := fun k => (h k).1.2.1
    ended := R.ended
    gave := p
    gave_act := fun k s => ((h k).2 s).2.1
    gave_after := fun k s => by
      obtain ⟨i, x⟩ := (h k).1.1
      obtain ⟨i', x'⟩ := ((h k).2 s).1
      rw [x, x']; exact R.put_after k s _ _
    only_gives := fun e q => by
      rcases R.words e _ q with f | ⟨c, i, rfl⟩
      · exact .inl f
      · cases o : R.op c with
        | take => obtain ⟨k, rfl⟩ := R.take_all c o; exact absurd q ((h k).1.2.2.2 i)
        | put =>
          obtain ⟨k, s, rfl⟩ := R.put_all c o
          exact .inr ⟨k, s, ((h k).2 s).2.2.2 i (by rw [q]; simp)⟩
    use := fun k e => (G.act e).isUse = true ∧
      ((∃ i, e = R.ev (R.take k) i) ∨ (R.ended k ∧ ∃ i, e = R.ev (R.put k) i))
    use_after := by
      rintro k e ⟨u, ⟨i, rfl⟩ | ⟨s, i, rfl⟩⟩
      · exact (h k).1.2.2.1 i u
      · obtain ⟨j, x⟩ := (h k).1.1
        rw [x]; exact R.put_after k s _ _
    use_before := by
      rintro k e ⟨u, ⟨i, rfl⟩ | ⟨_, i, rfl⟩⟩ s
      · obtain ⟨j, x⟩ := ((h k).2 s).1
        rw [x]; exact R.put_after k s _ _
      · exact ((h k).2 s).2.2.1 i u }
  have own (e) (u : (G.act e).isUse = true) : ∃ k, S.use k e := by
    obtain ⟨c, i, rfl⟩ := R.uses e u
    cases o : R.op c with
    | take => obtain ⟨k, rfl⟩ := R.take_all c o; exact ⟨k, u, .inl ⟨i, rfl⟩⟩
    | put => obtain ⟨k, s, rfl⟩ := R.put_all c o; exact ⟨k, u, .inr ⟨s, i, rfl⟩⟩
  obtain ⟨j, uj⟩ := own a ha
  obtain ⟨k, uk⟩ := own b hb
  by_cases e : j = k
  · subst e
    have in_call (c i i') : R.ev c i = R.ev c i' ∨ G.hb (R.ev c i) (R.ev c i') ∨
        G.hb (R.ev c i') (R.ev c i) := by
      rcases Nat.lt_trichotomy i i' with h | h | h
      · exact .inr (.inl (R.po _ _ _ h))
      · exact .inl (by rw [Fin.ext h])
      · exact .inr (.inr (R.po _ _ _ h))
    rcases uj with ⟨_, ⟨i, rfl⟩ | ⟨s, i, rfl⟩⟩ <;> rcases uk with ⟨_, ⟨l, rfl⟩ | ⟨s', l, rfl⟩⟩
    · exact in_call _ _ _
    · exact .inr (.inl (R.put_after _ s' _ _))
    · exact .inr (.inr (R.put_after _ s _ _))
    · exact in_call _ _ _
  · exact .inr (S.no_race uj uk e)

/-- Two threads take what a slot holds and put it back, one after the other. -/
def twoTakes : List (SlotOp × List Act) := [
  (.take, [.swap .acquire 0 0 1, .use false]),
  (.put, [.use true, .store .release 0 0]),
  (.take, [.swap .acquire 0 0 1, .use false]),
  (.put, [.use true, .store .release 0 0])]

/-- `SlotRun` allows a real run: Desk.lean says why that matters. -/
theorem possible : ∃ (G : Graph) (R : SlotRun G), ∃ j k, R.ended j ∧ R.ended k ∧ j ≠ k := by
  have k : Coherent (twoTakes.map Prod.snd).flatten := by decide
  have h : Laid (twoTakes.map Prod.snd) := by decide
  refine ⟨Graph.ofList _ k, {
    Call := Fin (twoTakes.map Prod.snd).length
    op := fun c => (twoTakes.map Prod.fst)[c]
    trace := fun c => (twoTakes.map Prod.snd)[c]
    fits := by decide
    ev := h.ev k, ev_act := h.ev_act k, ev_one := h.ev_one k, po := h.po k
    words := h.words k, uses := h.uses k
    Num := Fin 2
    take := fun n => if n = 0 then (0 : Fin 4) else (2 : Fin 4)
    take_op := by decide
    take_one := by decide
    take_all := by decide
    ended := fun _ => True
    put := fun n => if n = 0 then (1 : Fin 4) else (3 : Fin 4)
    put_op := by decide
    put_all := by decide
    put_after := fun n _ i j => h.calls k _ _ i j (by revert n; decide) },
    (0 : Fin 2), (1 : Fin 2), trivial, trivial, (by decide : (0 : Fin 2) ≠ 1)⟩

end SlotRun
end Rc11
open Rc11

#print axioms Rc11.SlotRun.no_race
#print axioms Rc11.SlotRun.possible
