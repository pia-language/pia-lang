/-
The contract stage's rules for buffers and for code that is erased
(ADR 0122, amendment 1, step 2b). Contract.lean has the rules for control
flow and calls over one flat state; here a function sees buffers by its own
names, and a call lends some of them to the callee. This file proves:

1. `program_sound`: a program whose goals hold breaks nothing and meets its
   contracts, where after a call the caller still knows every buffer the
   callee's contract does not say it writes, and after a loop every buffer
   the loop does not write. Two conditions carry it, and neither is a goal
   about values: a function writes only what its contract says
   (`Verified`), and a call lends a buffer that is written under one name
   only (`Apart`).
2. `apart_needed` and `writes_needed`: without either it is false.
3. `erased_sound`: code marked `ghost` is proved and never compiled. When
   it writes only spec buffers, code that runs does not read them, and it
   terminates, each run of the compiled program is a run of the proved one
   as far as any other buffer shows, so the contracts hold of it.
4. `ends_needed`: without termination that is false. CallRule.lean proves
   when erased calls terminate (`total_sound`).

A buffer holds one value here: a slice's elements, and views of a part of a
buffer, are not modelled. A local buffer is one more parameter that the
contract says nothing about. Module state is in Contract.lean.
-/
namespace Pia.Buffers
abbrev Fn := Nat
abbrev Buf := Nat    -- a buffer's name within one function
abbrev Addr := Nat   -- where it is
variable {V : Type}

/-- What a function sees: a value under each name. -/
abbrev Store (V : Type) := Buf → V

inductive Code (V : Type) where
  | skip : Code V
  | set : Buf → (Store V → V) → Code V
  | seq : Code V → Code V → Code V
  | ite : (Store V → Prop) → Code V → Code V → Code V
  | assert : (Store V → Prop) → Code V
  | call : Fn → (Buf → Buf) → Code V   -- the callee's `p` is the caller's `r p`
  | loop : (Store V → Prop) → (inv : Store V → Prop) → Code V → Code V
  | ghost : Code V → Code V

structure Contract (V : Type) where
  pre : Store V → Prop
  post : Store V → Store V → Prop
  writes : Buf → Prop   -- its `out` and `inout` parameters

inductive Out (V : Type) where
  | ok : (Addr → V) → Out V
  | broke : Out V

def put (m : Addr → V) (a : Addr) (v : V) : Addr → V := fun x => if x = a then v else m x

/-- What the code does to memory, with the function's names at `e`. A
buffer is lent by address, never copied. -/
inductive Run (P : Fn → Code V) (C : Fn → Contract V) :
    Code V → (Buf → Addr) → (Addr → V) → Out V → Prop where
  | skip {e m} : Run P C .skip e m (.ok m)
  | set {b f e m} : Run P C (.set b f) e m (.ok (put m (e b) (f (m ∘ e))))
  | seq {a b e m n o} : Run P C a e m (.ok n) → Run P C b e n o → Run P C (.seq a b) e m o
  | seqB {a b e m} : Run P C a e m .broke → Run P C (.seq a b) e m .broke
  | then_ {b x y e m o} : b (m ∘ e) → Run P C x e m o → Run P C (.ite b x y) e m o
  | else_ {b x y e m o} : ¬ b (m ∘ e) → Run P C y e m o → Run P C (.ite b x y) e m o
  | holds {p e m} : p (m ∘ e) → Run P C (.assert p) e m (.ok m)
  | fails {p e m} : ¬ p (m ∘ e) → Run P C (.assert p) e m .broke
  | call {f r e m o} : (C f).pre (m ∘ (e ∘ r)) → Run P C (P f) (e ∘ r) m o →
      Run P C (.call f r) e m o
  | callB {f r e m} : ¬ (C f).pre (m ∘ (e ∘ r)) → Run P C (.call f r) e m .broke
  | done {b i x e m} : ¬ b (m ∘ e) → Run P C (.loop b i x) e m (.ok m)
  | again {b i x e m n o} : b (m ∘ e) → Run P C x e m (.ok n) → Run P C (.loop b i x) e n o →
      Run P C (.loop b i x) e m o
  | againB {b i x e m} : b (m ∘ e) → Run P C x e m .broke → Run P C (.loop b i x) e m .broke
  | ghost {x e m o} : Run P C x e m o → Run P C (.ghost x) e m o

/-- The buffers the code may write, taking a callee's from its contract. -/
def wr (C : Fn → Contract V) : Code V → Buf → Prop
  | .skip, _ => False
  | .set b _, q => q = b
  | .seq a b, q => wr C a q ∨ wr C b q
  | .ite _ x y, q => wr C x q ∨ wr C y q
  | .assert _, _ => False
  | .call f r, q => ∃ p, (C f).writes p ∧ r p = q
  | .loop _ _ x, q => wr C x q
  | .ghost x, q => wr C x q

/-- What a loop's body starts from: the invariant, and every buffer the loop
does not write as it was. -/
def inside (C : Fn → Contract V) (i : Store V → Prop) (x : Code V) (K : Store V → Prop) :
    Store V → Prop :=
  fun t => i t ∧ ∃ s, K s ∧ ∀ q, ¬ wr C x q → t q = s q

/-- What is known after the code, from what was known before it. -/
def after (C : Fn → Contract V) : Code V → (Store V → Prop) → Store V → Prop
  | .skip, K => K
  | .set b f, K => fun t => ∃ s, K s ∧ t = put s b (f s)
  | .seq a b, K => after C b (after C a K)
  | .ite b x y, K => fun t => after C x (fun s => K s ∧ b s) t ∨ after C y (fun s => K s ∧ ¬ b s) t
  | .assert p, K => fun s => K s ∧ p s
  | .call f r, K => fun t => ∃ s, K s ∧ (C f).post (s ∘ r) (t ∘ r) ∧
      ∀ q, (¬ ∃ p, (C f).writes p ∧ r p = q) → t q = s q
  | .loop b i x, K => fun s => inside C i x K s ∧ ¬ b s
  | .ghost x, K => after C x K

/-- The goals the code raises: a hypothesis and a claim each. -/
def goals (C : Fn → Contract V) : Code V → (Store V → Prop) →
    List ((Store V → Prop) × (Store V → Prop))
  | .skip, _ => []
  | .set _ _, _ => []
  | .seq a b, K => goals C a K ++ goals C b (after C a K)
  | .ite b x y, K => goals C x (fun s => K s ∧ b s) ++ goals C y (fun s => K s ∧ ¬ b s)
  | .assert p, K => [(K, p)]
  | .call f r, K => [(K, fun s => (C f).pre (s ∘ r))]
  | .loop b i x, K => (K, i) :: (after C x (fun s => inside C i x K s ∧ b s), i) ::
      goals C x (fun s => inside C i x K s ∧ b s)
  | .ghost x, K => goals C x K

def Holds (g : (Store V → Prop) × (Store V → Prop)) : Prop := ∀ s, g.1 s → g.2 s

/-- Each call lends a buffer the callee writes under one name only. -/
def Apart (C : Fn → Contract V) : Code V → Prop
  | .seq a b => Apart C a ∧ Apart C b
  | .ite _ x y => Apart C x ∧ Apart C y
  | .call f r => ∀ p q, (C f).writes p → r p = r q → p = q
  | .loop _ _ x => Apart C x
  | .ghost x => Apart C x
  | _ => True

/-- The goals about values that one function raises. -/
def Proved (C : Fn → Contract V) (c : Code V) (k : Contract V) : Prop :=
  ∀ s₀, k.pre s₀ →
    (∀ g ∈ goals C c (fun s => s = s₀), Holds g) ∧
    (∀ t, after C c (fun s => s = s₀) t → k.post s₀ t)

def Verified (P : Fn → Code V) (C : Fn → Contract V) : Prop :=
  ∀ f, Proved C (P f) (C f) ∧ Apart C (P f) ∧ (∀ q, wr C (P f) q → (C f).writes q)

/-- A buffer in `W` has no second name. -/
def Sep (W : Buf → Prop) (e : Buf → Addr) : Prop := ∀ p q, W p → e p = e q → p = q

theorem inside_inside (C : Fn → Contract V) (i : Store V → Prop) (x : Code V)
    (K : Store V → Prop) : inside C i x (inside C i x K) = inside C i x K := by
  funext t
  apply propext
  constructor
  · rintro ⟨hi, s, ⟨_, s', hk, h'⟩, h⟩
    exact ⟨hi, s', hk, fun q hq => (h q hq).trans (h' q hq)⟩
  · intro h
    exact ⟨h.1, t, h, fun _ _ => rfl⟩

theorem run_sound (P : Fn → Code V) (C : Fn → Contract V) (hv : Verified P C) :
    ∀ c e m o, Run P C c e m o → ∀ K : Store V → Prop, K (m ∘ e) → Apart C c →
      Sep (wr C c) e → (∀ g ∈ goals C c K, Holds g) →
      ∃ n, o = .ok n ∧ after C c K (n ∘ e) ∧
        ∀ a, (∀ p, wr C c p → e p ≠ a) → n a = m a := by
  intro c e m o h
  induction h with
  | skip => intro K hk _ _ _; exact ⟨_, rfl, hk, fun _ _ => rfl⟩
  | @set b f e m =>
    intro K hk _ hs _
    refine ⟨_, rfl, ⟨_, hk, ?_⟩, fun a ha => ?_⟩
    · funext q
      simp only [Function.comp, put]
      by_cases hq : q = b
      · simp [hq]
      · have : e q ≠ e b := fun h => hq (hs b q rfl h.symm).symm
        simp [hq, this]
    · have : a ≠ e b := fun h => ha b rfl h.symm
      simp [put, this]
  | seq _ _ iha ihb =>
    intro K hk hp hs hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨n, hn, ha, fa⟩ := iha K hk hp.1 (fun p q h => hs p q (.inl h)) (fun g m => hg g (.inl m))
    cases hn
    obtain ⟨n', hn', hb, fb⟩ := ihb _ ha hp.2 (fun p q h => hs p q (.inr h)) (fun g m => hg g (.inr m))
    exact ⟨n', hn', hb, fun a h => (fb a fun p w => h p (.inr w)).trans (fa a fun p w => h p (.inl w))⟩
  | seqB _ iha =>
    intro K hk hp hs hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨n, hn, _⟩ := iha K hk hp.1 (fun p q h => hs p q (.inl h)) (fun g m => hg g (.inl m))
    cases hn
  | then_ hb _ ih =>
    intro K hk hp hs hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨n, hn, ha, fa⟩ := ih _ ⟨hk, hb⟩ hp.1 (fun p q h => hs p q (.inl h)) (fun g m => hg g (.inl m))
    exact ⟨n, hn, .inl ha, fun a h => fa a fun p w => h p (.inl w)⟩
  | else_ hb _ ih =>
    intro K hk hp hs hg
    simp only [goals, List.mem_append] at hg
    obtain ⟨n, hn, ha, fa⟩ := ih _ ⟨hk, hb⟩ hp.2 (fun p q h => hs p q (.inr h)) (fun g m => hg g (.inr m))
    exact ⟨n, hn, .inr ha, fun a h => fa a fun p w => h p (.inr w)⟩
  | holds hp => intro K hk _ _ _; exact ⟨_, rfl, ⟨hk, hp⟩, fun _ _ => rfl⟩
  | fails hp =>
    intro K hk _ _ hg
    exact absurd (hg (K, _) (by simp [goals]) _ hk) hp
  | @call f r e m o hp _ ih =>
    intro K hk hap hs _
    obtain ⟨hpr, hapf, hw⟩ := hv f
    obtain ⟨hg, hpost⟩ := hpr _ hp
    have hs' : Sep (wr C (P f)) (e ∘ r) := fun p q w h =>
      hap p q (hw p w) (hs (r p) (r q) ⟨p, hw p w, rfl⟩ h)
    obtain ⟨n, hn, ha, fa⟩ := ih (fun x => x = m ∘ (e ∘ r)) rfl hapf hs' hg
    refine ⟨n, hn, ⟨_, hk, hpost _ ha, fun q hq => ?_⟩, fun a h => ?_⟩
    · exact fa (e q) fun p w h => hq ⟨p, hw p w, hs (r p) q ⟨p, hw p w, rfl⟩ h⟩
    · exact fa a fun p w => h (r p) ⟨p, hw p w, rfl⟩
  | @callB f r e m hp =>
    intro K hk _ _ hg
    exact absurd (hg (K, fun s => (C f).pre (s ∘ r)) (by simp [goals]) _ hk) hp
  | done hb =>
    intro K hk _ _ hg
    exact ⟨_, rfl, ⟨⟨hg (K, _) (by simp [goals]) _ hk, _, hk, fun _ _ => rfl⟩, hb⟩, fun _ _ => rfl⟩
  | @again b i x e m n o hb _ _ ihx ihl =>
    intro K hk hap hs hg
    have hi : i (m ∘ e) := hg (K, i) (by simp [goals]) _ hk
    have hstep := hg (after C x (fun s => inside C i x K s ∧ b s), i) (by simp [goals])
    have hx : ∀ g ∈ goals C x (fun s => inside C i x K s ∧ b s), Holds g :=
      fun g m => hg g (by simp [goals, m])
    have hin : inside C i x K (m ∘ e) := ⟨hi, _, hk, fun _ _ => rfl⟩
    obtain ⟨n', hn, ha, fa⟩ := ihx _ ⟨hin, hb⟩ hap hs hx
    cases hn
    have hin' : inside C i x K (n ∘ e) := by
      obtain ⟨_, s, ks, h⟩ := hin
      refine ⟨hstep _ ha, s, ks, fun q hq => Eq.trans ?_ (h q hq)⟩
      exact fa (e q) fun p w h => hq (hs p q w h ▸ w)
    obtain ⟨n', hn', hl, fl⟩ := ihl (inside C i x K) hin' hap hs (fun g m => by
      simp only [goals, inside_inside, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · exact fun _ h => h.1
      · exact hstep
      · exact hx g m)
    refine ⟨n', hn', ?_, fun a h => (fl a h).trans (fa a h)⟩
    simpa only [after, inside_inside] using hl
  | @againB b i x e m hb _ ihx =>
    intro K hk hap hs hg
    have hi : i (m ∘ e) := hg (K, i) (by simp [goals]) _ hk
    obtain ⟨n, hn, _⟩ := ihx (fun s => inside C i x K s ∧ b s) ⟨⟨hi, _, hk, fun _ _ => rfl⟩, hb⟩
      hap hs (fun g m => hg g (by simp [goals, m]))
    cases hn
  | ghost _ ih => intro K hk hap hs hg; exact ih K hk hap hs hg

/-- A program whose goals hold, started where its entry's precondition does,
with its buffers apart, meets the entry's contract. -/
theorem program_sound (P : Fn → Code V) (C : Fn → Contract V) (hv : Verified P C) (main : Fn)
    (e : Buf → Addr) (he : Sep (C main).writes e) (m : Addr → V) (hp : (C main).pre (m ∘ e)) :
    ∀ o, Run P C (P main) e m o → ∃ n, o = .ok n ∧ (C main).post (m ∘ e) (n ∘ e) := by
  intro o h
  obtain ⟨hpr, hap, hw⟩ := hv main
  obtain ⟨hg, hpost⟩ := hpr _ hp
  obtain ⟨n, hn, ha, _⟩ := run_sound P C hv _ _ _ _ h (fun x => x = m ∘ e) rfl hap
    (fun p q w => he p q (hw p w)) hg
  exact ⟨n, hn, hpost _ ha⟩

/-! ### Neither condition can go -/

/-- Lending one buffer under two names, one of them written: function 1 sets
its buffer 0 and says its buffer 1 is as it was. Its caller lends buffer 0
as both, and is proved to keep a value that it loses. -/
theorem apart_needed : ∃ (P : Fn → Code Int) (C : Fn → Contract Int),
    (∀ f, Proved C (P f) (C f) ∧ (∀ q, wr C (P f) q → (C f).writes q)) ∧
    ∃ m n, Run P C (P 0) id m (.ok n) ∧ ¬ (C 0).post m n := by
  refine ⟨fun f => if f = 0 then .call 1 (fun _ => 0) else .set 0 (fun _ => 7),
    fun f => if f = 0 then ⟨fun _ => True, fun s t => t 0 = s 0, fun q => q = 0⟩
      else ⟨fun _ => True, fun s t => t 1 = s 1, fun q => q = 0⟩, ?_,
    fun _ => 3, put (fun _ => 3) 0 7, .call trivial .set, by simp [put]⟩
  intro f
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun s₀ _ => ⟨by simp [goals, Holds], ?_⟩, ?_⟩
    · rintro t ⟨s, rfl, h, _⟩
      simpa using h
    · rintro q ⟨p, _, h⟩
      exact h.symm
  · simp only [hf, ite_false]
    refine ⟨fun s₀ _ => ⟨by simp [goals], ?_⟩, fun q h => h⟩
    rintro t ⟨s, rfl, rfl⟩
    simp [put]

/-- A function that writes a buffer its contract does not list: its caller
takes that buffer to be as it was. -/
theorem writes_needed : ∃ (P : Fn → Code Int) (C : Fn → Contract Int),
    (∀ f, Proved C (P f) (C f) ∧ Apart C (P f)) ∧
    ∃ m n, Run P C (P 0) id m (.ok n) ∧ ¬ (C 0).post m n := by
  refine ⟨fun f => if f = 0 then .call 1 id else .set 0 (fun _ => 7),
    fun f => ⟨fun _ => True, fun s t => f = 0 → t 0 = s 0, fun _ => False⟩, ?_,
    fun _ => 3, put (fun _ => 3) 0 7, .call trivial .set, by simp [put]⟩
  intro f
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun s₀ _ => ⟨by simp [goals, Holds], ?_⟩, fun _ _ h => h.elim⟩
    rintro t ⟨s, rfl, _, h⟩ _
    exact h 0 (by simp)
  · simp only [hf, ite_false]
    exact ⟨fun s₀ _ => ⟨by simp [goals], fun _ _ h => h.elim⟩, trivial⟩

/-! ### Code that is proved and erased -/

/-- What the compiled code does: no check is left in it, and no `ghost`. -/
inductive Exec (P : Fn → Code V) : Code V → (Buf → Addr) → (Addr → V) → (Addr → V) → Prop where
  | skip {e m} : Exec P .skip e m m
  | set {b f e m} : Exec P (.set b f) e m (put m (e b) (f (m ∘ e)))
  | seq {a b e m n o} : Exec P a e m n → Exec P b e n o → Exec P (.seq a b) e m o
  | then_ {b x y e m n} : b (m ∘ e) → Exec P x e m n → Exec P (.ite b x y) e m n
  | else_ {b x y e m n} : ¬ b (m ∘ e) → Exec P y e m n → Exec P (.ite b x y) e m n
  | assert {p e m} : Exec P (.assert p) e m m
  | call {f r e m n} : Exec P (P f) (e ∘ r) m n → Exec P (.call f r) e m n
  | done {b i x e m} : ¬ b (m ∘ e) → Exec P (.loop b i x) e m m
  | again {b i x e m n o} : b (m ∘ e) → Exec P x e m n → Exec P (.loop b i x) e n o →
      Exec P (.loop b i x) e m o
  | ghost {x e m} : Exec P (.ghost x) e m m

/-- `f` gives the same for stores that differ only in spec buffers `g`. -/
def Blind {A : Type} (g : Buf → Prop) (f : Store V → A) : Prop :=
  ∀ s t, (∀ q, ¬ g q → s q = t q) → f s = f t

/-- Code that runs neither reads nor writes a spec buffer, a spec buffer is
lent as one and only as one, and erased code writes nothing else. -/
def Clean (C : Fn → Contract V) (g : Fn → Buf → Prop) (me : Buf → Prop) : Code V → Prop
  | .skip => True
  | .set b f => ¬ me b ∧ Blind me f
  | .seq a b => Clean C g me a ∧ Clean C g me b
  | .ite b x y => Blind me b ∧ Clean C g me x ∧ Clean C g me y
  | .assert _ => True
  | .call f r => ∀ p, g f p ↔ me (r p)
  | .loop b _ x => Blind me b ∧ Clean C g me x
  | .ghost x => ∀ q, wr C x q → me q

/-- Every piece of erased code ends, from any memory. -/
def Ends (P : Fn → Code V) (C : Fn → Contract V) : Code V → Prop
  | .seq a b => Ends P C a ∧ Ends P C b
  | .ite _ x y => Ends P C x ∧ Ends P C y
  | .loop _ _ x => Ends P C x
  | .ghost x => ∀ e m, ∃ o, Run P C x e m o
  | _ => True

/-- Code changes only what it may write, proved or not. -/
theorem run_frame (P : Fn → Code V) (C : Fn → Contract V)
    (hw : ∀ f q, wr C (P f) q → (C f).writes q) :
    ∀ c e m o, Run P C c e m o → ∀ n, o = .ok n →
      ∀ a, (∀ p, wr C c p → e p ≠ a) → n a = m a := by
  intro c e m o h
  induction h with
  | skip => intro n hn a _; cases hn; rfl
  | @set b f e m =>
    intro n hn a ha
    cases hn
    have : a ≠ e b := fun h => ha b rfl h.symm
    simp [put, this]
  | seq _ _ iha ihb =>
    intro n hn a ha
    exact (ihb n hn a fun p w => ha p (.inr w)).trans (iha _ rfl a fun p w => ha p (.inl w))
  | seqB => intro n hn; cases hn
  | then_ _ _ ih => intro n hn a ha; exact ih n hn a fun p w => ha p (.inl w)
  | else_ _ _ ih => intro n hn a ha; exact ih n hn a fun p w => ha p (.inr w)
  | holds => intro n hn a _; cases hn; rfl
  | fails => intro n hn; cases hn
  | @call f r e m o _ _ ih =>
    intro n hn a ha
    exact ih n hn a fun p w => ha (r p) ⟨p, hw f p w, rfl⟩
  | callB => intro n hn; cases hn
  | done => intro n hn a _; cases hn; rfl
  | again _ _ _ ihx ihl => intro n hn a ha; exact (ihl n hn a ha).trans (ihx _ rfl a ha)
  | againB => intro n hn; cases hn
  | ghost _ ih => intro n hn a ha; exact ih n hn a ha

/-- Two memories that differ only where `G` says. -/
def Like (G : Addr → Prop) (m n : Addr → V) : Prop := ∀ a, ¬ G a → m a = n a

/-- The proved program can follow the compiled one: it breaks, or ends with
the same memory but for the spec buffers. -/
theorem follows (P : Fn → Code V) (C : Fn → Contract V) (g : Fn → Buf → Prop)
    (hw : ∀ f q, wr C (P f) q → (C f).writes q)
    (hc : ∀ f, Clean C g (g f) (P f)) (hends : ∀ f, Ends P C (P f)) (G : Addr → Prop) :
    ∀ c e m n, Exec P c e m n → ∀ me, Clean C g me c → Ends P C c → (∀ q, me q ↔ G (e q)) →
      ∀ m', Like G m m' →
        Run P C c e m' .broke ∨ ∃ n', Run P C c e m' (.ok n') ∧ Like G n n' := by
  intro c e m n h
  have see : ∀ {me : Buf → Prop} {e : Buf → Addr} {m m' : Addr → V},
      (∀ q, me q ↔ G (e q)) → Like G m m' → ∀ q, ¬ me q → (m ∘ e) q = (m' ∘ e) q :=
    fun hm hl q hq => hl _ fun h => hq ((hm q).2 h)
  induction h with
  | skip => intro me _ _ _ m' hl; exact .inr ⟨m', .skip, hl⟩
  | @set b f e m =>
    intro me hcl _ hm m' hl
    refine .inr ⟨_, .set, fun a ha => ?_⟩
    simp only [put, hcl.2 _ _ (see hm hl), hl a ha]
  | seq _ _ iha ihb =>
    intro me hcl hen hm m' hl
    rcases iha me hcl.1 hen.1 hm m' hl with h | ⟨n', h, hl'⟩
    · exact .inl (.seqB h)
    · rcases ihb me hcl.2 hen.2 hm n' hl' with h' | ⟨o', h', hl''⟩
      · exact .inl (.seq h h')
      · exact .inr ⟨o', .seq h h', hl''⟩
  | then_ hb _ ih =>
    intro me hcl hen hm m' hl
    have hb' := hcl.1 _ _ (see hm hl) ▸ hb
    rcases ih me hcl.2.1 hen.1 hm m' hl with h | ⟨n', h, hl'⟩
    · exact .inl (.then_ hb' h)
    · exact .inr ⟨n', .then_ hb' h, hl'⟩
  | else_ hb _ ih =>
    intro me hcl hen hm m' hl
    have hb' := hcl.1 _ _ (see hm hl) ▸ hb
    rcases ih me hcl.2.2 hen.2 hm m' hl with h | ⟨n', h, hl'⟩
    · exact .inl (.else_ hb' h)
    · exact .inr ⟨n', .else_ hb' h, hl'⟩
  | @assert p e m =>
    intro me _ _ _ m' hl
    by_cases hp : p (m' ∘ e)
    · exact .inr ⟨m', .holds hp, hl⟩
    · exact .inl (.fails hp)
  | @call f r e m n _ ih =>
    intro me hcl _ hm m' hl
    by_cases hp : (C f).pre (m' ∘ (e ∘ r))
    · rcases ih (g f) (hc f) (hends f) (fun q => (hcl q).trans (hm (r q))) m' hl with h | ⟨n', h, hl'⟩
      · exact .inl (.call hp h)
      · exact .inr ⟨n', .call hp h, hl'⟩
    · exact .inl (.callB hp)
  | done hb =>
    intro me hcl _ hm m' hl
    exact .inr ⟨m', .done (hcl.1 _ _ (see hm hl) ▸ hb), hl⟩
  | again hb _ _ ihx ihl =>
    intro me hcl hen hm m' hl
    have hb' := hcl.1 _ _ (see hm hl) ▸ hb
    rcases ihx me hcl.2 hen hm m' hl with h | ⟨n', h, hl'⟩
    · exact .inl (.againB hb' h)
    · rcases ihl me hcl hen hm n' hl' with h' | ⟨o', h', hl''⟩
      · exact .inl (.again hb' h h')
      · exact .inr ⟨o', .again hb' h h', hl''⟩
  | @ghost x e m =>
    intro me hcl hen hm m' hl
    obtain ⟨o, h⟩ := hen e m'
    cases o with
    | broke => exact .inl (.ghost h)
    | ok n' =>
      refine .inr ⟨n', .ghost h, fun a ha => (hl a ha).trans ?_⟩
      exact (run_frame P C hw _ _ _ _ h n' rfl a fun p w he => ha (he ▸ (hm p).1 (hcl p w))).symm

/-- A compiled program meets its contract, with some values in the spec
buffers that it does not have: those the erased code would have given. -/
theorem erased_sound (P : Fn → Code V) (C : Fn → Contract V) (hv : Verified P C)
    (g : Fn → Buf → Prop) (hc : ∀ f, Clean C g (g f) (P f)) (hends : ∀ f, Ends P C (P f))
    (main : Fn) (e : Buf → Addr) (G : Addr → Prop) (hG : ∀ q, g main q ↔ G (e q))
    (he : Sep (C main).writes e) (m n : Addr → V) (hp : (C main).pre (m ∘ e))
    (h : Exec P (P main) e m n) :
    ∃ n', Like G n n' ∧ (C main).post (m ∘ e) (n' ∘ e) := by
  rcases follows P C g (fun f => (hv f).2.2) hc hends G _ _ _ _ h (g main) (hc main) (hends main)
    hG m (fun _ _ => rfl) with h' | ⟨n', h', hl⟩
  · obtain ⟨_, hn, _⟩ := program_sound P C hv main e he m hp _ h'
    cases hn
  · obtain ⟨_, hn, hq⟩ := program_sound P C hv main e he m hp _ h'
    cases hn
    exact ⟨n', hl, hq⟩

/-- Erased code that never ends proves anything: after `while true` nothing
is reached, so a function that gives 3 is proved to give 7. -/
theorem ends_needed : ∃ (P : Fn → Code Int) (C : Fn → Contract Int),
    Verified P C ∧ (∀ f, Clean C (fun _ _ => False) (fun _ => False) (P f)) ∧
    ∃ m n, Exec P (P 0) id m n ∧ ¬ (C 0).post m n := by
  refine ⟨fun _ => .seq (.ghost (.loop (fun _ => True) (fun _ => True) .skip)) (.set 0 (fun _ => 3)),
    fun _ => ⟨fun _ => True, fun _ t => t 0 = 7, fun q => q = 0⟩, ?_, ?_,
    fun _ => 0, put (fun _ => 0) 0 3, .seq .ghost .set, by simp [put]⟩
  · intro f
    refine ⟨fun s₀ _ => ⟨?_, ?_⟩, ⟨trivial, trivial⟩, ?_⟩
    · simp [goals, Holds]
    · rintro t ⟨s, ⟨_, h⟩, _⟩
      exact absurd trivial h
    · rintro q (h | h)
      · exact h.elim
      · exact h
  · intro f
    exact ⟨fun q h => h.elim, fun h => h, fun _ _ _ => rfl⟩

#print axioms program_sound
#print axioms apart_needed
#print axioms writes_needed
#print axioms erased_sound
#print axioms ends_needed
end Pia.Buffers
