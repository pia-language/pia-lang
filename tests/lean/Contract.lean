/-
The contract stage's rules (ADR 0122, amendment 1): which goals a piece of
code raises, what is known after it, and what proving the goals buys.

`src/verify/Encoder.h` walks a function's ops and raises goals. The
contract checker holds it to the rules stated here, and is proved against
them. This file proves, over a small language of code:

1. `program_sound`: if every goal the rules raise holds, and the entry's
   precondition holds of every start, no run breaks an assertion or a
   precondition, and every run that returns meets its contract.
2. `entry_needed`: without the entry's goal that is false. A `requires` on
   `main` was once assumed and never proved (#1691).
3. `covered`: a raised goal needs no proof of its own when a proved goal
   assumes no more and claims no less. This is what the checker compares.
4. `stands_in`: a function needs no goals of its own when its code was
   proved elsewhere, against other contracts for its callees, if each
   contract the proof took for a callee is refined by the callee's real one.
   An importer takes a module's proof this way.
5. `instance_ok`: a generic's proof, over every type, stands in for an
   instance under the same condition at the instance's type.
6. `callee_needed`: without that condition it is false. Instances were once
   discharged without comparing what their callees' contracts mean at the
   instance's types (#1724, #1748).
7. `state_sound`: an importer is proved from interfaces that say nothing of
   a module's state. That is sound when the module's own functions ask for
   and keep the state's invariant, at every call they make as well.
8. `reentry_needed`: without it at the calls it is false, since the code a
   module calls may call back into the module (#1892).
9. `listed_sound`: an importer may also name a state that the module's
   interface lists, and take a call with no `@changes` of it to leave it as
   it was, with no goal that says so (ADR 0144).
10. `mark_needed`: that is false unless such a function sets the state
    nowhere and calls only others like it.

The model is small on purpose: one flat state, no spreads, errors, overflow
or division, and a loop forgets all but its invariant. Buffers, aliasing and
erased code are in ContractBuffers.lean, recursion and termination in
CallRule.lean.
-/
namespace Pia.Contract
abbrev Fn := Nat
variable {S : Type}

/-- Code over a state `S`. A contract sits where Pia writes one. -/
inductive Code (S : Type) where
  | set : (S → S) → Code S
  | seq : Code S → Code S → Code S
  | ite : (S → Prop) → Code S → Code S → Code S
  | assert : (S → Prop) → Code S
  | call : Fn → Code S
  | loop : (S → Prop) → (inv : S → Prop) → Code S → Code S

structure Contract (S : Type) where
  pre : S → Prop
  post : S → S → Prop

inductive Out (S : Type) where
  | ok : S → Out S
  | broke : Out S   -- an assertion or a precondition was false

/-- What the code does. A call whose precondition is false breaks. -/
inductive Run (P : Fn → Code S) (C : Fn → Contract S) : Code S → S → Out S → Prop where
  | set {f s} : Run P C (.set f) s (.ok (f s))
  | seq {a b s t o} : Run P C a s (.ok t) → Run P C b t o → Run P C (.seq a b) s o
  | seqB {a b s} : Run P C a s .broke → Run P C (.seq a b) s .broke
  | then_ {b x y s o} : b s → Run P C x s o → Run P C (.ite b x y) s o
  | else_ {b x y s o} : ¬ b s → Run P C y s o → Run P C (.ite b x y) s o
  | holds {p s} : p s → Run P C (.assert p) s (.ok s)
  | fails {p s} : ¬ p s → Run P C (.assert p) s .broke
  | call {f s o} : (C f).pre s → Run P C (P f) s o → Run P C (.call f) s o
  | callB {f s} : ¬ (C f).pre s → Run P C (.call f) s .broke
  | done {b i x s} : ¬ b s → Run P C (.loop b i x) s (.ok s)
  | again {b i x s t o} : b s → Run P C x s (.ok t) → Run P C (.loop b i x) t o →
      Run P C (.loop b i x) s o
  | againB {b i x s} : b s → Run P C x s .broke → Run P C (.loop b i x) s .broke

/-- What is known after the code, from what was known before it. -/
def after (C : Fn → Contract S) : Code S → (S → Prop) → S → Prop
  | .set f, K => fun t => ∃ s, K s ∧ t = f s
  | .seq a b, K => after C b (after C a K)
  | .ite b x y, K => fun t => after C x (fun s => K s ∧ b s) t ∨ after C y (fun s => K s ∧ ¬ b s) t
  | .assert p, K => fun s => K s ∧ p s
  | .call f, K => fun t => ∃ s, K s ∧ (C f).post s t
  | .loop b i _, _ => fun s => i s ∧ ¬ b s

/-- The goals the code raises: a hypothesis and a claim each. -/
def goals (C : Fn → Contract S) : Code S → (S → Prop) → List ((S → Prop) × (S → Prop))
  | .set _, _ => []
  | .seq a b, K => goals C a K ++ goals C b (after C a K)
  | .ite b x y, K => goals C x (fun s => K s ∧ b s) ++ goals C y (fun s => K s ∧ ¬ b s)
  | .assert p, K => [(K, p)]
  | .call f, K => [(K, (C f).pre)]
  | .loop b i x, K => (K, i) :: (after C x (fun s => i s ∧ b s), i) :: goals C x (fun s => i s ∧ b s)

def Holds (g : (S → Prop) × (S → Prop)) : Prop := ∀ s, g.1 s → g.2 s


/-- The goals of one function hold: those of its code `c`, and its
postcondition at the return, taking `C` for its callees. -/
def VerifiedFn (C : Fn → Contract S) (c : Code S) (k : Contract S) : Prop :=
  ∀ s₀, k.pre s₀ →
    (∀ g ∈ goals C c (fun s => s = s₀), Holds g) ∧
    (∀ t, after C c (fun s => s = s₀) t → k.post s₀ t)

def Verified (P : Fn → Code S) (C : Fn → Contract S) : Prop :=
  ∀ f, VerifiedFn C (P f) (C f)

/-- `run_sound`, where what a caller knows of a callee may also come from its
runs, and not from its goals alone. -/
theorem run_sound_by (P : Fn → Code S) (C : Fn → Contract S)
    (hv : ∀ f s, (C f).pre s → (∀ g ∈ goals C (P f) (fun x => x = s), Holds g) ∧
      ∀ t, Run P C (P f) s (.ok t) → after C (P f) (fun x => x = s) t → (C f).post s t) :
    ∀ c s o, Run P C c s o → ∀ K : S → Prop, K s → (∀ g ∈ goals C c K, Holds g) →
      ∃ t, o = .ok t ∧ after C c K t := by
  intro c s o h
  induction h with
  | set => intro K hk _; exact ⟨_, rfl, _, hk, rfl⟩
  | seq _ _ iha ihb =>
    intro K hk hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨t, ht, ha⟩ := iha K hk (fun g m => hg g (.inl m))
    cases ht
    exact ihb _ ha (fun g m => hg g (.inr m))
  | seqB _ iha =>
    intro K hk hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨t, ht, _⟩ := iha K hk (fun g m => hg g (.inl m))
    cases ht
  | then_ hb _ ih =>
    intro K hk hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨t, ht, ha⟩ := ih _ ⟨hk, hb⟩ (fun g m => hg g (.inl m))
    exact ⟨t, ht, .inl ha⟩
  | else_ hb _ ih =>
    intro K hk hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨t, ht, ha⟩ := ih _ ⟨hk, hb⟩ (fun g m => hg g (.inr m))
    exact ⟨t, ht, .inr ha⟩
  | holds hp => intro K hk _; exact ⟨_, rfl, hk, hp⟩
  | fails hp =>
    intro K hk hg
    exact absurd (hg (K, _) (by simp [goals]) _ hk) hp
  | @call f s o hp hr ih =>
    intro K hk _
    obtain ⟨hg, hpost⟩ := hv f s hp
    obtain ⟨t, ht, ha⟩ := ih (fun x => x = s) rfl hg
    exact ⟨t, ht, s, hk, hpost t (ht ▸ hr) ha⟩
  | callB hp =>
    intro K hk hg
    exact absurd (hg (K, _) (by simp [goals]) _ hk) hp
  | done hb =>
    intro K hk hg
    exact ⟨_, rfl, hg _ (by simp [goals]; exact .inl rfl) _ hk, hb⟩
  | @again b i x s t o hb _ _ ihx ihl =>
    intro K hk hg
    have hi : i s := hg (K, i) (by simp [goals]) s hk
    have hb' := hg (after C x (fun s => i s ∧ b s), i) (by simp [goals])
    have hx : ∀ g ∈ goals C x (fun s => i s ∧ b s), Holds g :=
      fun g m => hg g (by simp [goals, m])
    obtain ⟨t', ht, ha⟩ := ihx _ ⟨hi, hb⟩ hx
    cases ht
    have hit : i t := hb' t ha
    exact ihl i hit (fun g m => by
      simp only [goals, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · exact fun _ h => h
      · exact hb'
      · exact hx g m)
  | @againB b i x s hb _ ihx =>
    intro K hk hg
    have hi : i s := hg (K, i) (by simp [goals]) s hk
    obtain ⟨t, ht, _⟩ := ihx (fun s => i s ∧ b s) ⟨hi, hb⟩ (fun g m => hg g (by simp [goals, m]))
    cases ht

theorem run_sound (P : Fn → Code S) (C : Fn → Contract S) (hv : Verified P C) :
    ∀ c s o, Run P C c s o → ∀ K : S → Prop, K s → (∀ g ∈ goals C c K, Holds g) →
      ∃ t, o = .ok t ∧ after C c K t :=
  run_sound_by P C fun f s h => ⟨(hv f s h).1, fun t _ => (hv f s h).2 t⟩

/-- A program is started by the operating system, which proves nothing, so
its entry's precondition is a goal of its own. -/
def Entry (C : Fn → Contract S) (main : Fn) : Prop := ∀ s, (C main).pre s

theorem program_sound (P : Fn → Code S) (C : Fn → Contract S) (main : Fn)
    (hv : Verified P C) (he : Entry C main) :
    ∀ s o, Run P C (P main) s o → ∃ t, o = .ok t ∧ (C main).post s t := by
  intro s o h
  obtain ⟨hg, hp⟩ := hv main s (he s)
  obtain ⟨t, ht, ha⟩ := run_sound P C hv _ _ _ h (fun x => x = s) rfl hg
  exact ⟨t, ht, hp t ha⟩

/-- #1691: without the entry goal a verified program breaks its contract.
`main` requires false, ensures 0 and gives 3. -/
theorem entry_needed : ∃ (P : Fn → Code Int) (C : Fn → Contract Int), Verified P C ∧
    ∃ s t, Run P C (P 0) s (.ok t) ∧ ¬ (C 0).post s t :=
  ⟨fun _ => .set (fun _ => 3), fun _ => ⟨fun _ => False, fun _ t => t = 0⟩,
   fun _ _ h => h.elim, 0, 3, .set, by decide⟩

/-- The coverage check: every goal the rules raise is implied by one that
was proved. A proved goal may have fewer hypotheses, never more. -/
theorem covered (raised proved : List ((S → Prop) × (S → Prop)))
    (hc : ∀ g ∈ raised, ∃ p ∈ proved, (∀ s, g.1 s → p.1 s) ∧ (∀ s, p.2 s → g.2 s))
    (hp : ∀ p ∈ proved, Holds p) : ∀ g ∈ raised, Holds g := by
  intro g m s h
  obtain ⟨p, mp, h1, h2⟩ := hc g m
  exact h2 s (hp p mp s (h1 s h))

/-! ### When another proof may stand in for a function's own -/

/-- `k` promises at least what `k'` does: it asks no more, and where `k'`
may be called it ensures no less. -/
def Refines (k k' : Contract S) : Prop :=
  (∀ s, k'.pre s → k.pre s) ∧ (∀ s t, k'.pre s → k.post s t → k'.post s t)

/-- The functions a piece of code calls. -/
def calls : Code S → List Fn
  | .set _ => []
  | .seq a b => calls a ++ calls b
  | .ite _ x y => calls x ++ calls y
  | .assert _ => []
  | .call f => [f]
  | .loop _ _ x => calls x

/-- Knowing more before, and taking better contracts for the callees, the
same goals still hold, and no more is possible after. -/
theorem refine_goals (C D : Fn → Contract S) : ∀ (c : Code S) (K L : S → Prop),
    (∀ f ∈ calls c, Refines (C f) (D f)) → (∀ s, K s → L s) →
    (∀ g ∈ goals D c L, Holds g) →
    (∀ g ∈ goals C c K, Holds g) ∧ (∀ t, after C c K t → after D c L t) := by
  intro c
  induction c with
  | set f =>
    intro K L _ hkl _
    exact ⟨by simp [goals], fun t ⟨s, hs, e⟩ => ⟨s, hkl s hs, e⟩⟩
  | seq a b iha ihb =>
    intro K L hr hkl hg
    simp only [goals, calls, List.mem_append] at hg hr
    obtain ⟨ga, aa⟩ := iha K L (fun f m => hr f (.inl m)) hkl (fun g m => hg g (.inl m))
    obtain ⟨gb, ab⟩ := ihb _ _ (fun f m => hr f (.inr m)) aa (fun g m => hg g (.inr m))
    refine ⟨fun g m => ?_, ab⟩
    simp only [goals, List.mem_append] at m
    exact m.elim (ga g) (gb g)
  | ite b x y ihx ihy =>
    intro K L hr hkl hg
    simp only [goals, calls, List.mem_append] at hg hr
    obtain ⟨gx, ax⟩ := ihx (fun s => K s ∧ b s) (fun s => L s ∧ b s)
      (fun f m => hr f (.inl m)) (fun s h => ⟨hkl s h.1, h.2⟩) (fun g m => hg g (.inl m))
    obtain ⟨gy, ay⟩ := ihy (fun s => K s ∧ ¬ b s) (fun s => L s ∧ ¬ b s)
      (fun f m => hr f (.inr m)) (fun s h => ⟨hkl s h.1, h.2⟩) (fun g m => hg g (.inr m))
    refine ⟨fun g m => ?_, fun t h => h.elim (fun h => .inl (ax t h)) (fun h => .inr (ay t h))⟩
    simp only [goals, List.mem_append] at m
    exact m.elim (gx g) (gy g)
  | assert p =>
    intro K L _ hkl hg
    have h := hg (L, p) (by simp [goals])
    refine ⟨fun g m => ?_, fun t ht => ⟨hkl t ht.1, ht.2⟩⟩
    simp only [goals, List.mem_singleton] at m
    subst m
    exact fun s hs => h s (hkl s hs)
  | call f =>
    intro K L hr hkl hg
    have h := hg (L, (D f).pre) (by simp [goals])
    obtain ⟨hpre, hpost⟩ := hr f (by simp [calls])
    refine ⟨fun g m => ?_, fun t ⟨s, hs, hp⟩ =>
      ⟨s, hkl s hs, hpost s t (h s (hkl s hs)) hp⟩⟩
    simp only [goals, List.mem_singleton] at m
    subst m
    exact fun s hs => hpre s (h s (hkl s hs))
  | loop b i x ih =>
    intro K L hr hkl hg
    have entry := hg (L, i) (by simp [goals])
    have turn := hg (after D x (fun s => i s ∧ b s), i) (by simp [goals])
    obtain ⟨gx, ax⟩ := ih (fun s => i s ∧ b s) (fun s => i s ∧ b s) hr
      (fun _ h => h) (fun g m => hg g (by simp [goals, m]))
    refine ⟨fun g m => ?_, fun _ h => h⟩
    simp only [goals, List.mem_cons] at m
    rcases m with rfl | rfl | m
    · exact fun s hs => entry s (hkl s hs)
    · exact fun s hs => turn s (ax s hs)
    · exact gx g m

/-- Code proved to meet `k'`, taking `D` for its callees, needs no goals of
its own to meet `k` under `C`, when `C` refines `D` at the functions it
calls and `k'` refines `k`. -/
theorem stands_in (C D : Fn → Contract S) (c : Code S) (k k' : Contract S)
    (hv : VerifiedFn D c k') (hr : ∀ f ∈ calls c, Refines (C f) (D f))
    (hk : Refines k' k) : VerifiedFn C c k := by
  intro s₀ hs
  obtain ⟨hg, hp⟩ := hv s₀ (hk.1 s₀ hs)
  obtain ⟨g, a⟩ := refine_goals C D c _ _ hr (fun _ h => h) hg
  exact ⟨g, fun t ht => hk.2 s₀ t hs (hp t (a t ht))⟩

/-- A generic: its code and contract at each type, and the contracts its
proof takes for its callees there. -/
structure Generic (T S : Type) where
  code : T → Code S
  contract : T → Contract S
  callees : T → Fn → Contract S

/-- What a generic's proof over stand-ins shows: its goals at every type. -/
def Generic.Proved {T : Type} (g : Generic T S) : Prop :=
  ∀ a, VerifiedFn (g.callees a) (g.code a) (g.contract a)

theorem instance_ok {T : Type} (C : Fn → Contract S) (g : Generic T S) (a : T)
    (hp : g.Proved)
    (hr : ∀ f ∈ calls (g.code a), Refines (C f) (g.callees a f)) :
    VerifiedFn C (g.code a) (g.contract a) :=
  stands_in C _ _ _ _ (hp a) hr ⟨fun _ h => h, fun _ _ _ h => h⟩

/-- How a function of the program is settled: by its own goals, or by
another proof that may stand in. -/
inductive Settled (P : Fn → Code S) (C : Fn → Contract S) (f : Fn) : Prop where
  | own : VerifiedFn C (P f) (C f) → Settled P C f
  | elsewhere (D : Fn → Contract S) (k : Contract S) : VerifiedFn D (P f) k →
      (∀ g ∈ calls (P f), Refines (C g) (D g)) → Refines k (C f) → Settled P C f

/-- A program whose every function is settled, and whose entry asks for
nothing, runs as its contracts say. -/
theorem settled_sound (P : Fn → Code S) (C : Fn → Contract S) (main : Fn)
    (hs : ∀ f, Settled P C f) (he : Entry C main) :
    ∀ s o, Run P C (P main) s o → ∃ t, o = .ok t ∧ (C main).post s t :=
  program_sound P C main (fun f => by
    cases hs f with
    | own h => exact h
    | elsewhere D k h hr hk => exact stands_in C D _ _ _ h hr hk) he

/-- #1724: a generic that calls `count` is proved to give 5, since the
generic `count` does. At the instance `count` is a more specific function
that gives 50. Every other function is verified, and the instance still
breaks its contract. -/
theorem callee_needed : ∃ (P : Fn → Code Int) (C : Fn → Contract Int)
    (g : Generic Unit Int), g.Proved ∧ P 0 = g.code () ∧ C 0 = g.contract () ∧
      (∀ f, f ≠ 0 → VerifiedFn C (P f) (C f)) ∧
      ∃ s t, Run P C (P 0) s (.ok t) ∧ ¬ (C 0).post s t := by
  refine ⟨fun f => if f = 0 then .call 1 else .set (fun _ => 50),
    fun f => ⟨fun _ => True, fun _ t => if f = 0 then t = 5 else t = 50⟩,
    ⟨fun _ => .call 1, fun _ => ⟨fun _ => True, fun _ t => t = 5⟩,
      fun _ _ => ⟨fun _ => True, fun _ t => t = 5⟩⟩, ?_, rfl, by simp, ?_, 0, 50, ?_, by simp⟩
  · intro _ s₀ _
    refine ⟨?_, fun t ⟨_, _, h⟩ => h⟩
    intro g m
    simp only [goals, List.mem_singleton] at m
    subst m
    exact fun _ _ => trivial
  · intro f hf s₀ _
    simp only [hf, ite_false]
    exact ⟨by simp [goals], fun t ⟨_, _, h⟩ => h⟩
  · exact .call trivial .set

/-! ### Module state -/

/-- A contract with a state's invariant asked for and kept. -/
def Contract.keep (I : S → Prop) (k : Contract S) : Contract S :=
  ⟨fun s => k.pre s ∧ I s, fun s t => k.post s t ∧ I t⟩

/-- The code with the state's invariant at each loop. -/
def Code.keep (I : S → Prop) : Code S → Code S
  | .seq a b => .seq (a.keep I) (b.keep I)
  | .ite b x y => .ite b (x.keep I) (y.keep I)
  | .loop b i x => .loop b (fun s => i s ∧ I s) (x.keep I)
  | c => c

/-- Code that cannot write the state: each of its own steps keeps `I`. -/
def Outside (I : S → Prop) : Code S → Prop
  | .set f => ∀ s, I s → I (f s)
  | .seq a b => Outside I a ∧ Outside I b
  | .ite _ x y => Outside I x ∧ Outside I y
  | .loop _ _ x => Outside I x
  | _ => True

/-- Code outside the module, proved without a word about the state, is
proved with the invariant asked for and kept at every call. -/
theorem outside_goals (I : S → Prop) (D : Fn → Contract S) : ∀ (c : Code S) (K L : S → Prop),
    Outside I c → (∀ s, L s → K s ∧ I s) → (∀ g ∈ goals D c K, Holds g) →
    (∀ g ∈ goals (fun f => (D f).keep I) (c.keep I) L, Holds g) ∧
    (∀ t, after (fun f => (D f).keep I) (c.keep I) L t → after D c K t ∧ I t) := by
  intro c
  induction c with
  | set f =>
    intro K L ho hl _
    refine ⟨by simp [Code.keep, goals], ?_⟩
    rintro t ⟨s, hs, rfl⟩
    exact ⟨⟨s, (hl s hs).1, rfl⟩, ho s (hl s hs).2⟩
  | seq a b iha ihb =>
    intro K L ho hl hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨ga, aa⟩ := iha K L ho.1 hl (fun g m => hg g (.inl m))
    obtain ⟨gb, ab⟩ := ihb _ _ ho.2 aa (fun g m => hg g (.inr m))
    refine ⟨fun g m => ?_, ab⟩
    simp only [Code.keep, goals, List.mem_append] at m
    exact m.elim (ga g) (gb g)
  | ite b x y ihx ihy =>
    intro K L ho hl hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨gx, ax⟩ := ihx (fun s => K s ∧ b s) (fun s => L s ∧ b s) ho.1
      (fun s h => ⟨⟨(hl s h.1).1, h.2⟩, (hl s h.1).2⟩) (fun g m => hg g (.inl m))
    obtain ⟨gy, ay⟩ := ihy (fun s => K s ∧ ¬ b s) (fun s => L s ∧ ¬ b s) ho.2
      (fun s h => ⟨⟨(hl s h.1).1, h.2⟩, (hl s h.1).2⟩) (fun g m => hg g (.inr m))
    refine ⟨fun g m => ?_, ?_⟩
    · simp only [Code.keep, goals, List.mem_append] at m
      exact m.elim (gx g) (gy g)
    · rintro t (h | h)
      · exact ⟨.inl (ax t h).1, (ax t h).2⟩
      · exact ⟨.inr (ay t h).1, (ay t h).2⟩
  | assert p =>
    intro K L _ hl hg
    refine ⟨fun g m s h => ?_, fun t h => ⟨⟨(hl t h.1).1, h.2⟩, (hl t h.1).2⟩⟩
    simp only [Code.keep, goals, List.mem_singleton] at m
    subst m
    exact hg (K, p) (by simp [goals]) s (hl s h).1
  | call f =>
    intro K L _ hl hg
    refine ⟨fun g m s h => ?_, ?_⟩
    · simp only [Code.keep, goals, List.mem_singleton] at m
      subst m
      exact ⟨hg (K, (D f).pre) (by simp [goals]) s (hl s h).1, (hl s h).2⟩
    · rintro t ⟨s, hs, h, hi⟩
      exact ⟨⟨s, (hl s hs).1, h⟩, hi⟩
  | loop b i x ih =>
    intro K L ho hl hg
    obtain ⟨gx, ax⟩ := ih (fun s => i s ∧ b s) (fun s => (i s ∧ I s) ∧ b s) ho
      (fun s h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun g m => hg g (by simp [goals, m]))
    refine ⟨fun g m => ?_, fun t h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    simp only [Code.keep, goals, List.mem_cons] at m
    rcases m with rfl | rfl | m
    · exact fun s h => ⟨hg (K, i) (by simp [goals]) s (hl s h).1, (hl s h).2⟩
    · exact fun s h => ⟨hg (after D x (fun s => i s ∧ b s), i) (by simp [goals]) s (ax s h).1,
        (ax s h).2⟩
    · exact gx g m

/-- Invariants are for the proof: writing more of them changes no run. -/
theorem run_keep (I : S → Prop) (P P' : Fn → Code S) (C : Fn → Contract S)
    (hp : ∀ f, P' f = P f ∨ P' f = (P f).keep I) : ∀ c s o, Run P C c s o →
    Run P' C c s o ∧ Run P' C (c.keep I) s o := by
  intro c s o h
  induction h with
  | set => exact ⟨.set, .set⟩
  | seq _ _ a b => exact ⟨.seq a.1 b.1, .seq a.2 b.2⟩
  | seqB _ a => exact ⟨.seqB a.1, .seqB a.2⟩
  | then_ h _ a => exact ⟨.then_ h a.1, .then_ h a.2⟩
  | else_ h _ a => exact ⟨.else_ h a.1, .else_ h a.2⟩
  | holds h => exact ⟨.holds h, .holds h⟩
  | fails h => exact ⟨.fails h, .fails h⟩
  | @call f u o h _ a =>
    have : Run P' C (P' f) u o := by
      rcases hp f with e | e <;> rw [e]
      · exact a.1
      · exact a.2
    exact ⟨.call h this, .call h this⟩
  | callB h => exact ⟨.callB h, .callB h⟩
  | done h => exact ⟨.done h, .done h⟩
  | again h _ _ a b => exact ⟨.again h a.1 b.1, .again h a.2 b.2⟩
  | againB h _ a => exact ⟨.againB h a.1, .againB h a.2⟩

/-- Importers are proved from interfaces that do not mention a module's
state. That is sound when each of the module's functions is proved with the
invariant asked for and kept, at every call it makes too, so that whatever
it calls may call back; when nothing outside writes the state; and when the
state starts with its invariant. -/
theorem state_sound (I : S → Prop) (P : Fn → Code S) (D : Fn → Contract S) (inside : Fn → Prop)
    (hin : ∀ f, inside f → VerifiedFn (fun g => (D g).keep I) (P f) ((D f).keep I))
    (hout : ∀ f, ¬ inside f → VerifiedFn D (P f) (D f) ∧ Outside I (P f))
    (main : Fn) (s : S) (hs : (D main).pre s) (hi : I s) :
    ∀ o, Run P (fun g => (D g).keep I) (P main) s o →
      ∃ t, o = .ok t ∧ (D main).post s t ∧ I t := by
  classical
  intro o h
  let P' : Fn → Code S := fun f => if inside f then P f else (P f).keep I
  have hp : ∀ f, P' f = P f ∨ P' f = (P f).keep I := fun f => by
    by_cases hf : inside f
    · exact .inl (ite_eq_left hf)
    · exact .inr (ite_eq_right hf)
  have hv : Verified P' (fun g => (D g).keep I) := fun f => by
    by_cases hf : inside f
    · simpa only [P', ite_eq_left hf] using hin f hf
    · simp only [P', ite_eq_right hf]
      intro s₀ h₀
      obtain ⟨hg, hq⟩ := (hout f hf).1 s₀ h₀.1
      obtain ⟨g', a'⟩ := outside_goals I D (P f) (fun s => s = s₀) (fun s => s = s₀) (hout f hf).2
        (fun s h => ⟨h, h ▸ h₀.2⟩) hg
      exact ⟨g', fun t h => ⟨hq t (a' t h).1, (a' t h).2⟩⟩
  have h' : Run P' (fun g => (D g).keep I) (P' main) s o := by
    obtain ⟨a, b⟩ := run_keep I P P' _ hp _ _ _ h
    rcases hp main with e | e <;> rw [e]
    · exact a
    · exact b
  obtain ⟨hg, hq⟩ := hv main s ⟨hs, hi⟩
  obtain ⟨t, ht, ha⟩ := run_sound P' _ hv _ _ _ h' (fun x => x = s) rfl hg
  exact ⟨t, ht, hq t ha⟩

/-- #1892: a module's function breaks the invariant, calls code it was
given on the interface alone, and mends it. The code calls `get`, which is
in the module and assumes the invariant. The state is `s.1` and a result is
`s.2`: 0 is `run`, 1 the code it was given, 2 `get`, and 1 is proved to give
at most 100. Every function is proved, and `run` gives 200. -/
theorem reentry_needed : ∃ (P : Fn → Code (Int × Int)) (D : Fn → Contract (Int × Int))
    (I : Int × Int → Prop),
    VerifiedFn D (P 0) ((D 0).keep I) ∧ (VerifiedFn D (P 1) (D 1) ∧ Outside I (P 1)) ∧
    (∀ f, f ≠ 0 → f ≠ 1 → VerifiedFn (fun g => (D g).keep I) (P f) ((D f).keep I)) ∧
    ∃ s t, (D 0).pre s ∧ I s ∧ Run P D (P 0) s (.ok t) ∧ ¬ (D 0).post s t := by
  refine ⟨fun f => if f = 0 then .seq (.set fun s => (200, s.2)) (.seq (.call 1) (.set fun s => (0, s.2)))
      else if f = 1 then .call 2 else .set fun s => (s.1, s.1),
    fun _ => ⟨fun _ => True, fun _ t => t.2 ≤ 100⟩, fun s => s.1 ≤ 100, ?_, ⟨?_, trivial⟩, ?_,
    (0, 0), (0, 200), trivial, by simp, ?_, by simp⟩
  · intro s₀ _
    refine ⟨by simp [goals, Holds], ?_⟩
    rintro t ⟨s, ⟨_, _, h⟩, rfl⟩
    exact ⟨h, by simp⟩
  · intro s₀ _
    refine ⟨by simp [goals, Holds], ?_⟩
    rintro t ⟨_, _, h⟩
    exact h
  · intro f h0 h1 s₀ hp
    simp only [h0, h1, ite_false]
    refine ⟨by simp [goals], ?_⟩
    rintro t ⟨s, rfl, rfl⟩
    exact ⟨hp.2, hp.2⟩
  · exact .seq .set (.seq (.call trivial (.call trivial .set)) .set)

/-! ### States that an interface lists -/

/-- Code that leaves what `view` shows as it was: nothing in it sets that to
something else, and it calls only functions of `Q`. This is what the walk
that works marks out asks of a body. -/
def Still {V : Type} (view : S → V) (Q : Fn → Prop) : Code S → Prop
  | .set f => ∀ s, view (f s) = view s
  | .seq a b => Still view Q a ∧ Still view Q b
  | .ite _ x y => Still view Q x ∧ Still view Q y
  | .assert _ => True
  | .call f => Q f
  | .loop _ _ x => Still view Q x

/-- `k`, and that what `view` shows is as it was where the function is in
`Q`: what a caller knows of a function whose entry has no `@changes`. -/
def Contract.still {V : Type} (view : S → V) (Q : Fn → Prop) (f : Fn) (k : Contract S) :
    Contract S :=
  ⟨k.pre, fun s t => k.post s t ∧ (Q f → view t = view s)⟩

theorem still_keep {V : Type} (view : S → V) (Q : Fn → Prop) (I : S → Prop) :
    ∀ c : Code S, Still view Q c → Still view Q (c.keep I) := by
  intro c
  induction c with
  | set _ => exact id
  | seq _ _ a b => exact fun h => ⟨a h.1, b h.2⟩
  | ite _ _ _ a b => exact fun h => ⟨a h.1, b h.2⟩
  | assert _ => exact id
  | call _ => exact id
  | loop _ _ _ a => exact fun h => a h

/-- Where every function of `Q` has such a body, none of them moves the view,
whatever its contract says. -/
theorem still_run {V : Type} (view : S → V) (Q : Fn → Prop) (P : Fn → Code S)
    (C : Fn → Contract S) (hq : ∀ f, Q f → Still view Q (P f)) :
    ∀ c s o, Run P C c s o → Still view Q c → ∀ t, o = .ok t → view t = view s := by
  intro c s o h
  induction h with
  | set => rintro hs _ ⟨⟩; exact hs _
  | seq _ _ a b => exact fun hs t e => (b hs.2 t e).trans (a hs.1 _ rfl)
  | seqB _ _ => rintro _ _ ⟨⟩
  | then_ _ _ a => exact fun hs => a hs.1
  | else_ _ _ a => exact fun hs => a hs.2
  | holds _ => rintro _ _ ⟨⟩; rfl
  | fails _ => rintro _ _ ⟨⟩
  | call _ _ a => exact fun hs => a (hq _ hs)
  | callB _ => rintro _ _ ⟨⟩
  | done _ => rintro _ _ ⟨⟩; rfl
  | again _ _ _ a b => exact fun hs t e => (b hs t e).trans (a hs _ rfl)
  | againB _ _ _ => rintro _ _ ⟨⟩

/-- An importer may name a listed state, `view`, in its contracts, and take a
call of a function that is not marked to leave it as it was (ADR 0144,
section 2). As `state_sound`, with those frames, `Q` being the functions with
no `@changes` of the state: it is sound when no body of `Q` sets the state or
calls a function outside `Q`, which is what piac checks of a promise and how
it works a mark out, and what pia-check checks of each unmarked function that a
module exports (`leaves` in tools/pia-check/States.pia). No goal has to state the frames. -/
theorem listed_sound {V : Type} (view : S → V) (Q : Fn → Prop) (I : S → Prop)
    (P : Fn → Code S) (D : Fn → Contract S) (inside : Fn → Prop)
    (hq : ∀ f, Q f → Still view Q (P f))
    (hin : ∀ f, inside f →
      VerifiedFn (fun g => ((D g).still view Q g).keep I) (P f) ((D f).keep I))
    (hout : ∀ f, ¬ inside f →
      VerifiedFn (fun g => (D g).still view Q g) (P f) (D f) ∧ Outside I (P f))
    (main : Fn) (s : S) (hs : (D main).pre s) (hi : I s) :
    ∀ o, Run P (fun g => ((D g).still view Q g).keep I) (P main) s o →
      ∃ t, o = .ok t ∧ (D main).post s t ∧ I t ∧ (Q main → view t = view s) := by
  classical
  intro o h
  let E : Fn → Contract S := fun g => (D g).still view Q g
  let P' : Fn → Code S := fun f => if inside f then P f else (P f).keep I
  have hp : ∀ f, P' f = P f ∨ P' f = (P f).keep I := fun f => by
    by_cases hf : inside f
    · exact .inl (ite_eq_left hf)
    · exact .inr (ite_eq_right hf)
  have hq' : ∀ f, Q f → Still view Q (P' f) := fun f h => by
    rcases hp f with e | e <;> rw [e]
    · exact hq f h
    · exact still_keep view Q I _ (hq f h)
  have hv : ∀ f, VerifiedFn (fun g => (E g).keep I) (P' f) ((D f).keep I) := fun f => by
    by_cases hf : inside f
    · simpa only [P', ite_eq_left hf] using hin f hf
    · simp only [P', ite_eq_right hf]
      intro s₀ h₀
      obtain ⟨hg, hd⟩ := (hout f hf).1 s₀ h₀.1
      obtain ⟨g', a'⟩ := outside_goals I E (P f) (fun s => s = s₀) (fun s => s = s₀) (hout f hf).2
        (fun s h => ⟨h, h ▸ h₀.2⟩) hg
      exact ⟨g', fun t h => ⟨hd t (a' t h).1, (a' t h).2⟩⟩
  have frame := still_run view Q P' (fun g => (E g).keep I) hq'
  have h' : Run P' (fun g => (E g).keep I) (P' main) s o := by
    obtain ⟨a, b⟩ := run_keep I P P' _ hp _ _ _ h
    rcases hp main with e | e <;> rw [e]
    · exact a
    · exact b
  obtain ⟨hg, hd⟩ := hv main s ⟨hs, hi⟩
  obtain ⟨t, ht, ha⟩ := run_sound_by P' (fun g => (E g).keep I)
    (fun f s h => ⟨(hv f s h).1, fun t r a =>
      let k := (hv f s h).2 t a
      ⟨⟨k.1, fun q => frame _ _ _ r (hq' f q) t rfl⟩, k.2⟩⟩)
    _ _ _ h' (fun x => x = s) rfl hg
  exact ⟨t, ht, (hd t ha).1, (hd t ha).2, fun q => frame _ _ _ h' (hq' main q) t ht⟩

/-- Without the check a caller proves what is not so: 1 sets the state to 1
through 2, has no mark, and says nothing of it, and 0 takes it to be as it
was. Every function is proved. -/
theorem mark_needed : ∃ (P : Fn → Code Int) (D : Fn → Contract Int) (Q : Fn → Prop),
    (∀ f, VerifiedFn (fun g => (D g).still id Q g) (P f) (D f)) ∧ Q 1 ∧ ¬ Q 2 ∧
    ∃ t, (D 0).pre 0 ∧ Run P D (P 0) 0 (.ok t) ∧ ¬ (D 0).post 0 t := by
  refine ⟨fun f => if f = 0 then .call 1 else if f = 1 then .call 2 else .set fun _ => 1,
    fun f => ⟨fun _ => True, fun s t => f = 0 → t = s⟩, fun f => f = 1, ?_, rfl, by simp, 1,
    trivial, .call trivial (.call trivial .set), by simp⟩
  intro f s₀ _
  by_cases h0 : f = 0
  · subst h0
    refine ⟨by simp [goals, Holds, Contract.still], ?_⟩
    rintro t ⟨_, rfl, h⟩ _
    exact h.2 rfl
  · refine ⟨?_, fun _ _ h => absurd h h0⟩
    by_cases h1 : f = 1 <;> simp [h0, h1, goals, Holds, Contract.still]

/-! ### States with a name of their own

ADR 0144, section 3: `let line (id : int) : mutable t` is one state of type
`!pia.names<t>`, a value for each integer. The verifier holds it as an SMT
array: `pia.names.at` is `select`, `pia.names.put` is `store` and
`pia.names.fill` is the constant array. The rules of Pia.Check.Values and
Pia.Check.Asked for the three (classes 246 to 248) read them so. -/

/-- What every name's state holds. -/
abbrev Names (V : Type) := Int → V

/-- `line k <- v`. -/
def Names.put {V : Type} (s : Names V) (k : Int) (v : V) : Names V := fun j => if j = k then v else s j

/-- `line k` after `line k <- v` is v, and any other name's is as it was. -/
theorem names_put {V : Type} (s : Names V) (k j : Int) (v : V) :
    (s.put k v) j = if j = k then v else s j := rfl

/-- What piac makes of `@changes(line k)`, that the states are the old ones
with that of k as it is now, says that every other name's is as it was. -/
theorem names_frame {V : Type} (s t : Names V) (k : Int) :
    t = s.put k (t k) ↔ ∀ j, j ≠ k → t j = s j := by
  constructor
  · intro h j hj
    rw [h]
    exact if_neg hj
  · intro h
    funext j
    by_cases hj : j = k
    · subst hj; exact (if_pos rfl).symm
    · exact (h j hj).trans (if_neg hj).symm

/-- The same of a mark that lists several names, in any order, and twice or
not. -/
theorem names_frames {V : Type} (t : Names V) : ∀ (ks : List Int) (s : Names V),
    t = ks.foldl (fun u k => u.put k (t k)) s ↔ ∀ j, j ∉ ks → t j = s j := by
  intro ks
  induction ks with
  | nil => intro s; exact ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (by simp)⟩
  | cons k ks ih =>
    intro s
    refine (ih (s.put k (t k))).trans ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · have hk : j ≠ k := fun e => hj (e ▸ List.mem_cons_self)
      exact (h j fun m => hj (List.mem_cons_of_mem _ m)).trans (if_neg hk)
    · by_cases hk : j = k
      · subst hk; exact (if_pos rfl).symm
      · exact (h j (by simp [hk, hj])).trans (if_neg hk).symm

/-- Assigning the state of a name marks it as used, and does nothing else to
the marks, so whatever a function assigns, no name is unused again. -/
theorem used_stays : ∀ (ks : List Int) (used : Names Bool) (j : Int),
    used j = true → (ks.foldl (fun u k => u.put k true) used) j = true := by
  intro ks
  induction ks with
  | nil => intro _ _ h; exact h
  | cons k ks ih =>
    intro used j h
    refine ih _ j ?_
    show (if j = k then true else used j) = true
    split
    · rfl
    · exact h

/-- What any thread may do to the names that were given and to the handles that
there are, wherever they are kept: in a variable, a record, a lambda or memory.
`asks` is whether a handle is made only for a name that was given, which is the
goal at each literal. -/
inductive Moves (asks : Prop) (x : Names Bool × (Int → Prop)) : Names Bool × (Int → Prop) → Prop where
  | refl : Moves asks x x
  /-- Assigns the state of `k`, which gives the name if it was not. -/
  | assign {used has} (k : Int) : Moves asks x (used, has) → Moves asks x (used.put k true, has)
  | make {used has} (k : Int) : Moves asks x (used, has) → (asks → used k = true) →
      Moves asks x (used, fun j => j = k ∨ has j)
  /-- Ends some handles. One that is handed over is there still. -/
  | drop {used has has'} : Moves asks x (used, has) → (∀ j, has' j → has j) → Moves asks x (used, has')

/-- So a name that was given is given after whatever ran, and the name of any
handle was: what a function knows of its own handles after a call that runs
other tasks, and what a lambda knows of those it captures or is passed. -/
theorem given_stays {x y : Names Bool × (Int → Prop)} (m : Moves True x y)
    (h : ∀ j, x.2 j → x.1 j = true) :
    (∀ j, x.1 j = true → y.1 j = true) ∧ ∀ j, y.2 j → y.1 j = true := by
  induction m with
  | refl => exact ⟨fun _ hj => hj, h⟩
  | @assign used _ k _ ih =>
    exact ⟨fun j hj => used_stays [k] used j (ih.1 j hj), fun j hj => used_stays [k] used j (ih.2 j hj)⟩
  | make k _ a ih =>
    refine ⟨ih.1, fun j hj => ?_⟩
    rcases hj with e | hj
    · subst e; exact a trivial
    · exact ih.2 j hj
  | drop _ sub ih => exact ⟨ih.1, fun j hj => ih.2 j (sub j hj)⟩

/-- Without the goal at the literal, a handle may be of a name nobody gave. -/
theorem given_needed : ∃ y : Names Bool × (Int → Prop),
    Moves False (fun _ => false, fun _ => False) y ∧ ∃ j, y.2 j ∧ y.1 j = false :=
  ⟨_, .make 0 .refl False.elim, 0, .inl rfl, rfl⟩

/-- A name that is made while the ones before it are used is none of them, so
what is done to its state leaves theirs alone. -/
theorem fresh_apart {V : Type} (used : Names Bool) (s t : Names V) (a b : Int)
    (ha : used a = true) (hb : used b = false) (only : t = s.put b (t b)) : a ≠ b ∧ t a = s a := by
  have hab : a ≠ b := fun e => by rw [e, hb] at ha; exact absurd ha (by decide)
  exact ⟨hab, (names_frame s t b).1 only a hab⟩

/-- A name of a type that ends would not do: with as many names used as there
are, none is left for the next. -/
theorem int_needed : (∃ used : Bool → Bool, ∀ k, used k = true) ∧
    ∀ used : List Int, ∃ k, k ∉ used := by
  refine ⟨⟨fun _ => true, fun _ => rfl⟩, fun used => ?_⟩
  have high : ∀ (l : List Int), ∃ m, ∀ k ∈ l, k < m := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨m, h⟩ := ih
      refine ⟨max m (x + 1), fun k hk => ?_⟩
      rcases List.mem_cons.1 hk with e | e
      · subst e; omega
      · have := h k e; omega
  obtain ⟨m, h⟩ := high used
  exact ⟨m, fun hm => absurd (h m hm) (by omega)⟩

/-! ### Sides: what other threads may do

ADR 0144, section 4. Several threads take steps of a state with names, each
where it holds a side that may. A function takes at most one step each time it
is called, and piac proves of its contract that it stands: whatever step
somebody else may take next, the contract still says what is so. Then the
proof of a thread, which speaks of no other, holds of its runs among any
others, in any order of all their steps: `threads_sound`.

A function that takes no step of its own, but calls some that do, needs no such
proof: `stands_run` says of its body what `Among.call` says of a step, that
others go first and then the body runs as if alone, and that what they do after
it could have been done before.

A thread has values of its own, `l`, which say what sides it holds; and what
only its proof has, `g`, such as a `let spec`. -/

section Sides
variable {L G V : Type}

/-- What a function asks for and gives: its caller's values and the state, as
they were just before its step, then as they are; `mark` is its `@changes`. -/
structure Shared (L G V : Type) where
  pre : L → Names V → Prop
  mark : L → Int → Prop
  post : L → G → Names V → L → Names V → Prop

inductive Prog (L G V : Type) where
  | set : (L → L) → Prog L G V
  | seq : Prog L G V → Prog L G V → Prog L G V
  | ite : (L → Prop) → Prog L G V → Prog L G V → Prog L G V
  | loop : (L → Prop) → Prog L G V → Prog L G V
  | call : Fn → Prog L G V
  /-- What only a proof reads and does: a `let spec`, or an `assert`. -/
  | ghost : (L → G → Names V → G) → Prog L G V
  | assert : (L → G → Names V → Prop) → Prog L G V

/-- A thread's run with nobody else about, as its proof takes it to be. `none`
is one that broke what a function asks for, or an `assert`. -/
inductive Alone (C : Fn → Shared L G V) :
    Prog L G V → L → G → Names V → Option (L × G × Names V) → Prop where
  | set {f l g s} : Alone C (.set f) l g s (some (f l, g, s))
  | seq {a b l g s l' g' s' o} :
      Alone C a l g s (some (l', g', s')) → Alone C b l' g' s' o → Alone C (.seq a b) l g s o
  | seqB {a b l g s} : Alone C a l g s none → Alone C (.seq a b) l g s none
  | then_ {b x y l g s o} : b l → Alone C x l g s o → Alone C (.ite b x y) l g s o
  | else_ {b x y l g s o} : ¬ b l → Alone C y l g s o → Alone C (.ite b x y) l g s o
  | done {b x l g s} : ¬ b l → Alone C (.loop b x) l g s (some (l, g, s))
  | round {b x l g s l' g' s' o} : b l → Alone C x l g s (some (l', g', s')) →
      Alone C (.loop b x) l' g' s' o → Alone C (.loop b x) l g s o
  | roundB {b x l g s} : b l → Alone C x l g s none → Alone C (.loop b x) l g s none
  | call {f l g s l' t} : (C f).pre l s → (C f).post l g s l' t →
      Alone C (.call f) l g s (some (l', g, t))
  | callB {f l g s} : ¬ (C f).pre l s → Alone C (.call f) l g s none
  | ghost {f l g s} : Alone C (.ghost f) l g s (some (l, f l g s, s))
  | holds {p l g s} : p l g s → Alone C (.assert p) l g s (some (l, g, s))
  | fails {p l g s} : ¬ p l g s → Alone C (.assert p) l g s none

/-- `may l e v w`: while this thread has the values `l`, somebody else may take
the state of `e` from `v` to `w`. That a name was given is a part of its state,
so that somebody gives a new one is such a step too. -/
abbrev Rights (L V : Type) := L → Int → V → V → Prop

/-- What others do in between, any number of steps. -/
inductive Others (may : Rights L V) (l : L) : Names V → Names V → Prop where
  | refl {s} : Others may l s s
  | step {s t e v} : Others may l s t → may l e (t e) v → Others may l s (t.put e v)

theorem Others.trans {may : Rights L V} {l : L} {s t u : Names V}
    (a : Others may l s t) (b : Others may l t u) : Others may l s u := by
  induction b with
  | refl => exact a
  | step _ h ih => exact .step ih h

/-- The same thread's run among others, who may take steps before each of its
own. What only its proof does is not there. -/
inductive Among (C : Fn → Shared L G V) (may : Rights L V) :
    Prog L G V → L → Names V → Option (L × Names V) → Prop where
  | set {f l s} : Among C may (.set f) l s (some (f l, s))
  | seq {a b l s l' s' o} :
      Among C may a l s (some (l', s')) → Among C may b l' s' o → Among C may (.seq a b) l s o
  | seqB {a b l s} : Among C may a l s none → Among C may (.seq a b) l s none
  | then_ {b x y l s o} : b l → Among C may x l s o → Among C may (.ite b x y) l s o
  | else_ {b x y l s o} : ¬ b l → Among C may y l s o → Among C may (.ite b x y) l s o
  | done {b x l s} : ¬ b l → Among C may (.loop b x) l s (some (l, s))
  | round {b x l s l' s' o} : b l → Among C may x l s (some (l', s')) →
      Among C may (.loop b x) l' s' o → Among C may (.loop b x) l s o
  | roundB {b x l s} : b l → Among C may x l s none → Among C may (.loop b x) l s none
  | call {f l s s' l' t} : Others may l s s' → (C f).pre l s' →
      (∀ g, (C f).post l g s' l' t) → Among C may (.call f) l s (some (l', t))
  | callB {f l s s'} : Others may l s s' → ¬ (C f).pre l s' → Among C may (.call f) l s none
  | ghost {f l s} : Among C may (.ghost f) l s (some (l, s))
  | assert {p l s} : Among C may (.assert p) l s (some (l, s))

/-- What piac proves of a function that takes a step. `inside` is its lemma for
a name in its mark: the contract says as much after another's step. `outside`
is the one for any other name, whose state is as it was: it says so of the
states before and after with that step taken in both. `gives`: only a name in
the mark may lose a side, so that others may do more to it. -/
structure Stands (may : Rights L V) (k : Shared L G V) : Prop where
  inside : ∀ l g s l' t e v, k.post l g s l' t → k.mark l e → may l' e (t e) v →
    k.post l g s l' (t.put e v)
  frame : ∀ l g s l' t e, k.post l g s l' t → ¬ k.mark l e → t e = s e
  outside : ∀ l g s l' t e v, k.post l g s l' t → ¬ k.mark l e → may l e (t e) v →
    k.post l g (s.put e v) l' (t.put e v)
  gives : ∀ l g s l' t e v w, k.post l g s l' t → ¬ k.mark l e → may l' e v w → may l e v w

/-- The thread's own code gives no side away but by a call. -/
def Holding (may : Rights L V) : Prog L G V → Prop
  | .set f => ∀ l e v w, may (f l) e v w → may l e v w
  | .seq a b => Holding may a ∧ Holding may b
  | .ite _ a b => Holding may a ∧ Holding may b
  | .loop _ a => Holding may a
  | .call _ | .ghost _ | .assert _ => True

theorem Others.mono {may : Rights L V} {l l' : L} (h : ∀ e v w, may l' e v w → may l e v w)
    {s t : Names V} (o : Others may l' s t) : Others may l s t := by
  induction o with
  | refl => exact .refl
  | step _ m ih => exact .step ih (h _ _ _ m)

/-- What others do after a call could have been done before it. -/
theorem before_call {may : Rights L V} {k : Shared L G V} (hk : Stands may k) [Nonempty G]
    {l l' : L} {s t t' : Names V} (hp : ∀ g, k.post l g s l' t) (o : Others may l' t t') :
    ∃ s', Others may l s s' ∧ ∀ g, k.post l g s' l' t' := by
  induction o with
  | refl => exact ⟨s, .refl, hp⟩
  | @step t' e v _ m ih =>
    obtain ⟨s', hs, hq⟩ := ih
    by_cases he : k.mark l e
    · exact ⟨s', hs, fun g => hk.inside _ _ _ _ _ _ _ (hq g) he m⟩
    · obtain ⟨g₀⟩ := ‹Nonempty G›
      have m' := hk.gives _ _ _ _ _ _ _ _ (hq g₀) he m
      have same := hk.frame _ _ _ _ _ _ (hq g₀) he
      exact ⟨s'.put e v, .step hs (same ▸ m'), fun g => hk.outside _ _ _ _ _ _ _ (hq g) he m'⟩

/-- Each run among others ends as one with nobody about does, from where others
could have taken the state before it began. -/
theorem stands_run (C : Fn → Shared L G V) (may : Rights L V) (hC : ∀ f, Stands may (C f))
    [Nonempty G] {c : Prog L G V} {l : L} {s : Names V} {o : Option (L × Names V)}
    (h : Among C may c l s o) : Holding may c →
    (∀ l' t, o = some (l', t) → ∀ t', Others may l' t t' → ∃ s₀, Others may l s s₀ ∧
      ∀ g, Alone C c l g s₀ none ∨ ∃ g', Alone C c l g s₀ (some (l', g', t'))) ∧
    (o = none → ∃ s₀, Others may l s s₀ ∧ ∀ g, Alone C c l g s₀ none) := by
  induction h with
  | set =>
    refine fun hh => ⟨fun l' t e t' ot => ?_, nofun⟩
    cases e
    exact ⟨t', ot.mono (hh _), fun g => .inr ⟨g, .set⟩⟩
  | seq _ _ iha ihb =>
    rintro ⟨ha, hb⟩
    refine ⟨fun l' t e t' ot => ?_, fun e => ?_⟩
    · obtain ⟨s₁, o₁, r₁⟩ := (ihb hb).1 _ _ e _ ot
      obtain ⟨s₀, o₀, r₀⟩ := (iha ha).1 _ _ rfl _ o₁
      refine ⟨s₀, o₀, fun g => ?_⟩
      rcases r₀ g with b | ⟨g₁, r⟩
      · exact .inl (.seqB b)
      · rcases r₁ g₁ with b | ⟨g₂, r'⟩
        · exact .inl (.seq r b)
        · exact .inr ⟨g₂, .seq r r'⟩
    · obtain ⟨s₁, o₁, r₁⟩ := (ihb hb).2 e
      obtain ⟨s₀, o₀, r₀⟩ := (iha ha).1 _ _ rfl _ o₁
      refine ⟨s₀, o₀, fun g => ?_⟩
      rcases r₀ g with b | ⟨g₁, r⟩
      · exact .seqB b
      · exact .seq r (r₁ g₁)
  | seqB _ iha =>
    rintro ⟨ha, _⟩
    refine ⟨nofun, fun _ => ?_⟩
    obtain ⟨s₀, o₀, r₀⟩ := (iha ha).2 rfl
    exact ⟨s₀, o₀, fun g => .seqB (r₀ g)⟩
  | then_ hb _ ih =>
    rintro ⟨hx, _⟩
    refine ⟨fun l' t e t' ot => ?_, fun e => ?_⟩
    · obtain ⟨s₀, o₀, r₀⟩ := (ih hx).1 _ _ e _ ot
      exact ⟨s₀, o₀, fun g => (r₀ g).imp (.then_ hb) fun ⟨g', r⟩ => ⟨g', .then_ hb r⟩⟩
    · obtain ⟨s₀, o₀, r₀⟩ := (ih hx).2 e
      exact ⟨s₀, o₀, fun g => .then_ hb (r₀ g)⟩
  | else_ hb _ ih =>
    rintro ⟨_, hy⟩
    refine ⟨fun l' t e t' ot => ?_, fun e => ?_⟩
    · obtain ⟨s₀, o₀, r₀⟩ := (ih hy).1 _ _ e _ ot
      exact ⟨s₀, o₀, fun g => (r₀ g).imp (.else_ hb) fun ⟨g', r⟩ => ⟨g', .else_ hb r⟩⟩
    · obtain ⟨s₀, o₀, r₀⟩ := (ih hy).2 e
      exact ⟨s₀, o₀, fun g => .else_ hb (r₀ g)⟩
  | done hb =>
    refine fun _ => ⟨fun l' t e t' ot => ?_, nofun⟩
    cases e
    exact ⟨t', ot, fun g => .inr ⟨g, .done hb⟩⟩
  | round hb _ _ iha ihb =>
    intro hh
    refine ⟨fun l' t e t' ot => ?_, fun e => ?_⟩
    · obtain ⟨s₁, o₁, r₁⟩ := (ihb hh).1 _ _ e _ ot
      obtain ⟨s₀, o₀, r₀⟩ := (iha hh).1 _ _ rfl _ o₁
      refine ⟨s₀, o₀, fun g => ?_⟩
      rcases r₀ g with b | ⟨g₁, r⟩
      · exact .inl (.roundB hb b)
      · rcases r₁ g₁ with b | ⟨g₂, r'⟩
        · exact .inl (.round hb r b)
        · exact .inr ⟨g₂, .round hb r r'⟩
    · obtain ⟨s₁, o₁, r₁⟩ := (ihb hh).2 e
      obtain ⟨s₀, o₀, r₀⟩ := (iha hh).1 _ _ rfl _ o₁
      refine ⟨s₀, o₀, fun g => ?_⟩
      rcases r₀ g with b | ⟨g₁, r⟩
      · exact .roundB hb b
      · exact .round hb r (r₁ g₁)
  | roundB hb _ iha =>
    intro hh
    refine ⟨nofun, fun _ => ?_⟩
    obtain ⟨s₀, o₀, r₀⟩ := (iha hh).2 rfl
    exact ⟨s₀, o₀, fun g => .roundB hb (r₀ g)⟩
  | @call f l s s' l₁ t₁ os hp hq =>
    refine fun _ => ⟨fun l' t e t' ot => ?_, nofun⟩
    cases e
    obtain ⟨s₀, o₀, r₀⟩ := before_call (hC f) hq ot
    refine ⟨s₀, os.trans o₀, fun g => ?_⟩
    by_cases h : (C f).pre l s₀
    · exact .inr ⟨g, .call h (r₀ g)⟩
    · exact .inl (.callB h)
  | callB os hp => exact fun _ => ⟨nofun, fun _ => ⟨_, os, fun _ => .callB hp⟩⟩
  | @ghost f l s =>
    refine fun _ => ⟨fun l' t e t' ot => ?_, nofun⟩
    cases e
    exact ⟨t', ot, fun g => .inr ⟨_, .ghost⟩⟩
  | @assert p l s =>
    refine fun _ => ⟨fun l' t e t' ot => ?_, nofun⟩
    cases e
    refine ⟨t', ot, fun g => ?_⟩
    by_cases h : p l g t'
    · exact .inr ⟨g, .holds h⟩
    · exact .inl (.fails h)

/-- A thread that is proved as if it were alone, from what others cannot undo,
breaks nothing that a function asks for in any run among them, and what is
proved of its end is so. -/
theorem threads_sound (C : Fn → Shared L G V) (may : Rights L V) (hC : ∀ f, Stands may (C f))
    [Nonempty G] (c : Prog L G V) (hc : Holding may c) (K : L → Names V → Prop)
    (Q : L → Names V → Prop) (stands : ∀ l s e v, K l s → may l e (s e) v → K l (s.put e v))
    (proved : ∀ l g s o, K l s → Alone C c l g s o → ∃ l' g' t, o = some (l', g', t) ∧ Q l' t)
    (l : L) (s : Names V) (hk : K l s) (o : Option (L × Names V)) (h : Among C may c l s o) :
    ∃ l' t, o = some (l', t) ∧ Q l' t := by
  have keeps : ∀ t, Others may l s t → K l t := by
    intro t ot
    induction ot with
    | refl => exact hk
    | step _ m ih => exact stands _ _ _ _ ih m
  obtain ⟨g⟩ := ‹Nonempty G›
  have hr := stands_run C may hC h hc
  cases o with
  | none =>
    obtain ⟨s₀, o₀, r₀⟩ := hr.2 rfl
    obtain ⟨_, _, _, e, _⟩ := proved _ _ _ _ (keeps _ o₀) (r₀ g)
    cases e
  | some x =>
    obtain ⟨l', t⟩ := x
    obtain ⟨s₀, o₀, r₀⟩ := hr.1 _ _ rfl _ .refl
    rcases r₀ g with b | ⟨g', r⟩
    · obtain ⟨_, _, _, e, _⟩ := proved _ _ _ _ (keeps _ o₀) b
      cases e
    · obtain ⟨_, _, _, e, q⟩ := proved _ _ _ _ (keeps _ o₀) r
      cases e
      exact ⟨_, _, rfl, q⟩

/-- Without `Stands`: 0 adds one to a count that is 0 and says that it is 1, and
1 asks for just that. Alone the two in a row break nothing. Where others may add
to the count too, 1 may find 2. -/
theorem stands_needed : ∃ (C : Fn → Shared Unit Unit Int) (may : Rights Unit Int) (c : Prog Unit Unit Int),
    (∀ g o, Alone C c () g (fun _ => 0) o → o ≠ none) ∧ Among C may c () (fun _ => 0) none := by
  refine ⟨fun f => if f = 0
      then ⟨fun _ s => s 0 = 0, fun _ e => e = 0, fun _ _ _ _ t => t 0 = 1⟩
      else ⟨fun _ s => s 0 = 1, fun _ e => e = 0, fun _ _ _ _ _ => True⟩,
    fun _ e v w => e = 0 ∧ w = v + 1, .seq (.call 0) (.call 1), ?_, ?_⟩
  · intro g o h hn
    subst hn
    cases h with
    | seq a b =>
      cases a with
      | call _ q => cases b with | callB p => exact p (by simpa using q)
    | seqB a => cases a with | callB p => exact p (by simp)
  · refine .seq (l' := ()) (s' := fun e => if e = 0 then 1 else 0) (.call .refl (by simp) (by simp)) ?_
    refine .callB (.step (e := 0) (v := 2) .refl ⟨rfl, by simp⟩) ?_
    simp [Names.put]
end Sides

#print axioms program_sound
#print axioms entry_needed
#print axioms settled_sound
#print axioms instance_ok
#print axioms callee_needed
#print axioms state_sound
#print axioms reentry_needed
#print axioms listed_sound
#print axioms mark_needed
#print axioms names_frames
#print axioms used_stays
#print axioms given_stays
#print axioms given_needed
#print axioms fresh_apart
#print axioms int_needed
#print axioms threads_sound
#print axioms stands_needed
end Pia.Contract
