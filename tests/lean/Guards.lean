/-!
Why a goal at each step is enough (ADR 0144, section 1).

A theory's step has a guard, as a pop needs a value. The model gives the step a
definition for every state, and the axioms say nothing of what it is where the
guard fails. So nothing may depend on that: `needs` is the goal that piac makes
of a claim that takes steps (`src/irgen/Guards.cpp`, `needs`), and `guarded`
says that where it holds, the claim says the same whatever the step is where its
guard fails.

A claim is read as piac's contracts are: the right of an `&&`, an `||` or a
`==>` counts only where the left leaves the answer open, an arm of an `if` only
where it is taken, and a quantifier's body at every value.
-/

namespace Pia.Guards

/-- A state's term over variables of the sort: a variable, or a step taken from
one. -/
inductive Term where
  | var (n : Nat)
  | step (t : Term)

/-- A claim about states. `atom` reads two of them, as `count (pop s) < count s`
does. -/
inductive Claim (S : Type) where
  | atom (p : S → S → Prop) (a b : Term)
  | not (c : Claim S)
  | and (a b : Claim S)
  | or (a b : Claim S)
  | ite (c a b : Claim S)
  | all (n : Nat) (c : Claim S)
  | any (n : Nat) (c : Claim S)

variable {S : Type}

/-- The variables' values, with n's changed. -/
def upd (e : Nat → S) (n : Nat) (s : S) : Nat → S := fun m => if m = n then s else e m

def Term.val (f : S → S) (e : Nat → S) : Term → S
  | .var n => e n
  | .step t => f (t.val f e)

/-- What a claim says when the step is f. -/
def Claim.says (f : S → S) : Claim S → (Nat → S) → Prop
  | .atom p a b, e => p (a.val f e) (b.val f e)
  | .not c, e => ¬ c.says f e
  | .and a b, e => a.says f e ∧ b.says f e
  | .or a b, e => a.says f e ∨ b.says f e
  | .ite c a b, e => (c.says f e → a.says f e) ∧ (¬ c.says f e → b.says f e)
  | .all n c, e => ∀ s, c.says f (upd e n s)
  | .any n c, e => ∃ s, c.says f (upd e n s)

/-- Each step in a term is taken under the guard g. -/
def Term.needs (g : S → Prop) (f : S → S) (e : Nat → S) : Term → Prop
  | .var _ => True
  | .step t => t.needs g f e ∧ g (t.val f e)

/-- The goal piac makes of a claim. An `any` asks at every value too. -/
def Claim.needs (g : S → Prop) (f : S → S) : Claim S → (Nat → S) → Prop
  | .atom _ a b, e => a.needs g f e ∧ b.needs g f e
  | .not c, e => c.needs g f e
  | .and a b, e => a.needs g f e ∧ (¬ a.says f e ∨ b.needs g f e)
  | .or a b, e => a.needs g f e ∧ (a.says f e ∨ b.needs g f e)
  | .ite c a b, e => c.needs g f e ∧ (c.says f e → a.needs g f e) ∧ (¬ c.says f e → b.needs g f e)
  | .all n c, e => ∀ s, c.needs g f (upd e n s)
  | .any n c, e => ∀ s, c.needs g f (upd e n s)

/-- A step that is the same as f wherever the guard holds. -/
def Agrees (g : S → Prop) (f h : S → S) : Prop := ∀ s, g s → h s = f s

theorem term_guarded (g : S → Prop) (f h : S → S) (ha : Agrees g f h) (e : Nat → S) :
    ∀ t : Term, t.needs g f e → t.val h e = t.val f e
  | .var _, _ => rfl
  | .step t, hn => by
    simp only [Term.val]
    rw [term_guarded g f h ha e t hn.1]
    exact ha _ hn.2

/-- Where the goal holds, a claim says the same whatever the step is where its
guard fails. -/
theorem guarded (g : S → Prop) (f h : S → S) (ha : Agrees g f h) :
    ∀ (c : Claim S) (e : Nat → S), c.needs g f e → (c.says h e ↔ c.says f e) := by
  intro c
  induction c with
  | atom p a b =>
    intro e hn
    simp only [Claim.says]
    rw [term_guarded g f h ha e a hn.1, term_guarded g f h ha e b hn.2]
  | not c ih => intro e hn; exact not_congr (ih e hn)
  | and a b iha ihb =>
    intro e hn
    have ea := iha e hn.1
    simp only [Claim.says]
    constructor
    · rintro ⟨x, y⟩
      have x' := ea.1 x
      exact ⟨x', (ihb e (hn.2.resolve_left (fun n => n x'))).1 y⟩
    · rintro ⟨x, y⟩
      exact ⟨ea.2 x, (ihb e (hn.2.resolve_left (fun n => n x))).2 y⟩
  | or a b iha ihb =>
    intro e hn
    have ea := iha e hn.1
    simp only [Claim.says]
    rcases hn.2 with x | nb
    · exact ⟨fun _ => .inl x, fun _ => .inl (ea.2 x)⟩
    · exact or_congr ea (ihb e nb)
  | ite c a b ihc iha ihb =>
    intro e hn
    have ec := ihc e hn.1
    simp only [Claim.says]
    constructor
    · rintro ⟨x, y⟩
      exact ⟨fun k => (iha e (hn.2.1 k)).1 (x (ec.2 k)),
        fun k => (ihb e (hn.2.2 k)).1 (y (fun q => k (ec.1 q)))⟩
    · rintro ⟨x, y⟩
      exact ⟨fun k => (iha e (hn.2.1 (ec.1 k))).2 (x (ec.1 k)),
        fun k => (ihb e (hn.2.2 (fun q => k (ec.2 q)))).2 (y (fun q => k (ec.2 q)))⟩
  | all n c ih => intro e hn; exact forall_congr' (fun s => ih _ (hn s))
  | any n c ih => intro e hn; exact exists_congr (fun s => ih _ (hn s))

/-- So a claim proved of one step holds of every other that agrees with it
under the guard: what a model says elsewhere is never used. -/
theorem model_free (g : S → Prop) (f h : S → S) (ha : Agrees g f h) (c : Claim S)
    (hn : ∀ e, c.needs g f e) (hc : ∀ e, c.says f e) : ∀ e, c.says h e :=
  fun e => (guarded g f h ha c e (hn e)).2 (hc e)

/-- The goal is needed: a claim that takes a step without its guard may hold of
one step and not of another that agrees with it under the guard. Here a pop of
nothing gives nothing, or gives one. -/
theorem guard_needed : ∃ (g : Nat → Prop) (f h : Nat → Nat) (c : Claim Nat), Agrees g f h ∧
    (∀ e, c.says f e) ∧ ¬ ∀ e, c.says h e := by
  refine ⟨fun s => 0 < s, fun s => s - 1, fun s => if s = 0 then 1 else s - 1,
    .atom (fun a b => a ≤ b) (.step (.var 0)) (.var 0), ?_, ?_, ?_⟩
  · intro s hs
    simp [Nat.pos_iff_ne_zero.1 hs]
  · intro e
    simp [Claim.says, Term.val]
  · intro hc
    have := hc (fun _ => 0)
    simp [Claim.says, Term.val] at this

end Pia.Guards
