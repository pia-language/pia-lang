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
#print axioms fresh_apart
#print axioms int_needed
end Pia.Contract
