/-
What a call may give the goals after it (ADR 0122, amendment 1, step 2d).
tools/pia-check/Calls.pia reads a contract's terms and a caller's, and lets a
fact of the caller stand when it is one of the contract's postconditions with
the call's own terms put for the contract's constants. This file proves:

1. `eval_image`: a contract's term, with a caller's closed terms put for its
   constants, says of the caller's values what the contract's says of theirs.
2. `refutes_sound`: a proved precondition goal gives the fact that repeats it.
3. `promise_sound`: whatever the caller's constants are, when the facts before
   the call hold, there are values for what the call makes under which those
   facts still hold and so does everything the call promises, each promise on
   the path its preconditions were proved on.
4. `chain_sound`: so a run of facts, each step a call's or one that follows
   from those before it, has values that meet it all, and a goal that it
   contradicts is a point that no values reach.
5. `meaning_sound`: a clause that holds of every argument where what it asks
   for does (tools/pia-check/Meaning.pia), with closed terms for its
   constants, follows from facts and conditions that say what it asks for.
   So it is a `follow` of 4, and a precondition may be proved from it.
6. `new_needed`, `apart_needed`, `pre_needed` and `closed_needed`: leave out
   that what the call makes is new, that two things it makes have two names,
   that the preconditions were proved without the promise, or that the terms
   put for constants are closed, and a false fact gets in. `asks_needed` says
   the same of what a clause of 5 asks for.

What it takes as given: that a contract's terms say what its source does, that
the callee's goals prove them (`Meets`), that what piac says of a function in
a specification is true of it (`Means`), and that each constant is one row of
the file, so a term here is the tree that a row stands for.
-/
namespace Pia.CallFacts

/-- An operator the rule must know, or any other. -/
inductive Op where
  | tru | neg | both | imp
  | other : Nat → Op

/-- A constant, a quantifier's variable, or an operator applied to terms. -/
inductive Term where
  | con : Nat → Term
  | var : Nat → Term
  | app : Op → List Term → Term

variable {U : Type}

abbrev Asg (U : Type) := Nat → U   -- the constants' values
abbrev Env (U : Type) := Nat → U   -- the quantified variables'

/-- What the operators mean. An operator sees its arguments as functions of
the quantified variables, so a quantifier is an operator too; what it says
depends on no variable that its arguments do not depend on. -/
structure Sem (U : Type) where
  op : Op → List (Env U → U) → Env U → U
  yes : U → Prop
  flat : ∀ f gs, (∀ g ∈ gs, ∀ e e', g e = g e') → ∀ e e', op f gs e = op f gs e'
  tru : ∀ e, yes (op .tru [] e)
  neg : ∀ g e, yes (op .neg [g] e) ↔ ¬ yes (g e)
  both : ∀ g h e, yes (op .both [g, h] e) ↔ yes (g e) ∧ yes (h e)
  imp : ∀ g h e, yes (op .imp [g, h] e) ↔ (yes (g e) → yes (h e))

mutual
def eval (S : Sem U) (a : Asg U) : Term → Env U → U
  | .con c, _ => a c
  | .var v, e => e v
  | .app f ts, e => S.op f (evals S a ts) e
def evals (S : Sem U) (a : Asg U) : List Term → List (Env U → U)
  | [] => []
  | t :: ts => eval S a t :: evals S a ts
end

mutual
/-- No quantified variable is read: `shut` in Calls.pia. Its check asks this
of every term under a term, bound or not. -/
def Closed : Term → Prop
  | .con _ => True
  | .var _ => False
  | .app _ ts => Closeds ts
def Closeds : List Term → Prop
  | [] => True
  | t :: ts => Closed t ∧ Closeds ts
end

mutual
/-- No constant that `N` holds of is read. -/
def Free (N : Nat → Prop) : Term → Prop
  | .con c => ¬ N c
  | .var _ => True
  | .app _ ts => Frees N ts
def Frees (N : Nat → Prop) : List Term → Prop
  | [] => True
  | t :: ts => Free N t ∧ Frees N ts
end

mutual
/-- The contract's term with `s c` put for each constant c. -/
def put (s : Nat → Term) : Term → Term
  | .con c => s c
  | .var v => .var v
  | .app f ts => .app f (puts s ts)
def puts (s : Nat → Term) : List Term → List Term
  | [] => []
  | t :: ts => put s t :: puts s ts
end

mutual
theorem eval_closed (S : Sem U) (a : Asg U) :
    ∀ t, Closed t → ∀ e e', eval S a t e = eval S a t e'
  | .con _, _, _, _ => by simp [eval]
  | .var _, h, _, _ => by simp [Closed] at h
  | .app f ts, h, e, e' => by
      simp only [eval]
      exact S.flat f _ (evals_closed S a ts (by simpa [Closed] using h)) e e'
theorem evals_closed (S : Sem U) (a : Asg U) :
    ∀ ts, Closeds ts → ∀ g ∈ evals S a ts, ∀ e e', g e = g e'
  | [], _, g, hg => by simp [evals] at hg
  | t :: ts, h, g, hg => by
      simp only [Closeds] at h
      simp only [evals, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact eval_closed S a t h.1
      · exact evals_closed S a ts h.2 g hg
end

mutual
theorem eval_free (S : Sem U) {N : Nat → Prop} {a b : Asg U} (h : ∀ c, ¬ N c → a c = b c) :
    ∀ t, Free N t → eval S a t = eval S b t
  | .con c, hc => by funext e; simp only [eval]; exact h c (by simpa [Free] using hc)
  | .var _, _ => by funext e; simp [eval]
  | .app f ts, ht => by
      funext e; simp only [eval]
      rw [evals_free S h ts (by simpa [Free] using ht)]
theorem evals_free (S : Sem U) {N : Nat → Prop} {a b : Asg U} (h : ∀ c, ¬ N c → a c = b c) :
    ∀ ts, Frees N ts → evals S a ts = evals S b ts
  | [], _ => by simp [evals]
  | t :: ts, ht => by
      simp only [Frees] at ht
      simp only [evals]; rw [eval_free S h t ht.1, evals_free S h ts ht.2]
end

variable [Inhabited U]

/-- The values the contract's constants have at the call. -/
def at_ (S : Sem U) (a : Asg U) (s : Nat → Term) : Asg U := fun c => eval S a (s c) (fun _ => default)

mutual
/-- Putting closed terms for constants is giving the constants their values. -/
theorem eval_image (S : Sem U) (a : Asg U) {s : Nat → Term} (h : ∀ c, Closed (s c)) :
    ∀ t, eval S a (put s t) = eval S (at_ S a s) t
  | .con c => by funext e; simp only [put, eval, at_]; exact eval_closed S a _ (h c) _ _
  | .var _ => by funext e; simp [put, eval]
  | .app f ts => by funext e; simp only [put, eval]; rw [evals_image S a h ts]
theorem evals_image (S : Sem U) (a : Asg U) {s : Nat → Term} (h : ∀ c, Closed (s c)) :
    ∀ ts, evals S a (puts s ts) = evals S (at_ S a s) ts
  | [] => by simp [puts, evals]
  | t :: ts => by simp only [puts, evals]; rw [eval_image S a h t, evals_image S a h ts]
end

/-- A fact or a goal holds: it is closed, so of any quantified variables. -/
def Holds (S : Sem U) (a : Asg U) (t : Term) : Prop := S.yes (eval S a t (fun _ => default))

/-- The claim q on the path ps, as piac writes it. -/
def on : List Term → Term → Term
  | [], q => q
  | p :: ps, q => .app .imp [p, on ps q]

theorem holds_on (S : Sem U) (a : Asg U) (q : Term) :
    ∀ ps, Holds S a (on ps q) ↔ ((∀ p ∈ ps, Holds S a p) → Holds S a q)
  | [] => by simp [on]
  | p :: ps => by
      have ih := holds_on S a q ps
      unfold Holds at ih ⊢
      simp only [on, eval, evals, S.imp, List.mem_cons, forall_eq_or_imp]
      rw [ih]
      exact ⟨fun h x => h x.1 x.2, fun h x y => h ⟨x, y⟩⟩

/-- `refutes`: a precondition goal asks for values on the path p where the
claim q fails. Proved, none are: that is the fact that q holds on p. -/
theorem refutes_sound (S : Sem U) (a : Asg U) (p q : Term)
    (h : ¬ Holds S a (.app .both [p, .app .neg [q]])) : Holds S a (on [p] q) := by
  rw [holds_on]
  intro hp
  have hp := hp p (by simp)
  unfold Holds at *
  simp only [eval, evals, S.both, S.neg] at h
  exact Classical.byContradiction fun hq => h ⟨hp, hq⟩

/-- With no path, piac writes the claim alone. -/
theorem refutes_plain (S : Sem U) (a : Asg U) (q : Term)
    (h : ¬ Holds S a (.app .both [.app .tru [], .app .neg [q]])) : Holds S a q := by
  have := refutes_sound S a _ q h
  rw [holds_on] at this
  exact this (by simp [Holds, eval, evals, S.tru])

structure Contract where
  pre : List Term
  post : List Term
  made : Nat → Prop   -- the constants for results and for buffers after

/-- What the callee's goals prove: from values that meet the preconditions it
gives some that meet the postconditions, and changes only what it makes. -/
def Meets (S : Sem U) (K : Contract) : Prop :=
  ∀ a : Asg U, (∀ r ∈ K.pre, Holds S a r) →
    ∃ b : Asg U, (∀ c, ¬ K.made c → b c = a c) ∧ ∀ q ∈ K.post, Holds S b q

/-- How a call puts the caller's terms for the contract's constants
(`stands_for` and `noted`). `N` are the caller's constants that nothing before
the call reads. -/
structure Fits (K : Contract) (s : Nat → Term) (N : Nat → Prop) : Prop where
  closed : ∀ c, Closed (s c)
  old : ∀ c, ¬ K.made c → Free N (s c)
  new : ∀ c, K.made c → ∃ v, s c = .con v ∧ N v
  apart : ∀ c d v, K.made c → K.made d → s c = .con v → s d = .con v → c = d

/-- One promise: a postcondition on a path, with each precondition proved on
the same path from the facts before the call. That is so of any values for
what the call makes, so the path may read them. -/
structure Promise (S : Sem U) (K : Contract) (s : Nat → Term)
    (before : Asg U → Prop) (ps : List Term) (q : Term) : Prop where
  post : q ∈ K.post
  pre : ∀ r ∈ K.pre, ∀ a, before a → Holds S a (on ps (put s r))

theorem promise_sound (S : Sem U) {K : Contract} {s : Nat → Term} {N : Nat → Prop}
    {before : Asg U → Prop} (hm : Meets S K) (hf : Fits K s N)
    (hb : ∀ a b, (∀ c, ¬ N c → a c = b c) → before a → before b)
    (a : Asg U) (ha : before a) :
    ∃ b : Asg U, (∀ c, ¬ N c → b c = a c) ∧ before b ∧
      ∀ ps q, Promise S K s before ps q → Holds S b (on ps (put s q)) := by
  classical
  by_cases hp : ∀ r ∈ K.pre, Holds S (at_ S a s) r
  · obtain ⟨m, hold, hpost⟩ := hm _ hp
    let b : Asg U := fun v => if h : ∃ c, K.made c ∧ s c = .con v then m h.choose else a v
    have hba : ∀ c, ¬ N c → b c = a c := by
      intro v hv
      have : ¬ ∃ c, K.made c ∧ s c = .con v := by
        rintro ⟨c, hc, hs⟩
        obtain ⟨w, hw, hN⟩ := hf.new c hc
        rw [hs] at hw; cases hw; exact hv hN
      simp [b, this]
    have hat : at_ S b s = m := by
      funext c
      by_cases hc : K.made c
      · obtain ⟨v, hv, _⟩ := hf.new c hc
        have hex : ∃ d, K.made d ∧ s d = .con v := ⟨c, hc, hv⟩
        have : hex.choose = c :=
          hf.apart _ _ v hex.choose_spec.1 hc hex.choose_spec.2 hv
        simp only [at_, hv, eval, b, dite_eq_left hex, this]
      · rw [hold c hc]
        exact congrFun (eval_free S hba (s c) (hf.old c hc)) _
    refine ⟨b, hba, hb a b (fun c hc => (hba c hc).symm) ha, ?_⟩
    intro ps q h
    rw [holds_on]
    intro _
    have := hpost q h.post
    unfold Holds at this ⊢
    rw [eval_image S b hf.closed, hat]
    exact this
  · -- A precondition fails at the call's values, so no promise is on its path.
    refine ⟨a, fun _ _ => rfl, ha, ?_⟩
    intro ps q h
    rw [holds_on]
    intro hps
    refine absurd ?_ hp
    intro r hr
    have := (holds_on S a _ ps).1 (h.pre r hr a ha) hps
    unfold Holds at this ⊢
    rwa [eval_image S a hf.closed] at this

/-- The facts of a function as its operations add them: `follow` adds what
every set of values that meets the facts so far meets, as a proved goal does,
and `call` everything one call promises. -/
inductive Chain (S : Sem U) : (Asg U → Prop) → (Asg U → Prop) → Prop where
  | nil {F : Asg U → Prop} : Chain S F F
  | follow {F G Q : Asg U → Prop} : Chain S F G → (∀ a, G a → Q a) → Chain S F (fun a => G a ∧ Q a)
  | call {F G : Asg U → Prop} {K s} {N : Nat → Prop} : Chain S F G → Meets S K → Fits K s N →
      (∀ a b, (∀ c, ¬ N c → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ ∀ ps q, Promise S K s G ps q → Holds S a (on ps (put s q)))

/-- Values that meet the facts at the start give values that meet them all. -/
theorem chain_sound (S : Sem U) {F G : Asg U → Prop} (h : Chain S F G) :
    (∃ a, F a) → ∃ a, G a := by
  induction h with
  | nil => exact id
  | follow _ hq ih => intro hF; obtain ⟨a, ha⟩ := ih hF; exact ⟨a, ha, hq a ha⟩
  | call _ hm hf hb ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hq⟩ := promise_sound S hm hf hb a ha
      exact ⟨b, hG, hq⟩

/-! ### What a function in a specification means -/

/-- z is t or one of what t joins: `within` in Meaning.pia. -/
inductive Within : Term → Term → Prop where
  | here {t} : Within t t
  | left {g h z} : Within g z → Within (.app .both [g, h]) z
  | right {g h z} : Within h z → Within (.app .both [g, h]) z

theorem within_sound (S : Sem U) (a : Asg U) {t z : Term} (h : Within t z) :
    Holds S a t → Holds S a z := by
  induction h with
  | here => exact id
  | left _ ih => intro ht; apply ih; unfold Holds at *; simp only [eval, evals, S.both] at ht; exact ht.1
  | right _ ih => intro ht; apply ih; unfold Holds at *; simp only [eval, evals, S.both] at ht; exact ht.2

/-- What piac says of every call of a function: `says` where `asks` holds.
A clause marked `always` is one with nothing in `asks`. -/
structure Meaning where
  asks : List Term
  says : Term

def Means (S : Sem U) (M : Meaning) : Prop :=
  ∀ a : Asg U, (∀ r ∈ M.asks, Holds S a r) → Holds S a M.says

/-- `stated`: each thing asked for is a part of a condition the fact is under
or of a fact before it. -/
theorem meaning_sound (S : Sem U) {M : Meaning} {s : Nat → Term} (hm : Means S M)
    (hs : ∀ c, Closed (s c)) (facts ps : List Term)
    (hr : ∀ r ∈ M.asks, ∃ t, (t ∈ ps ∨ t ∈ facts) ∧ Within t (put s r))
    (a : Asg U) (ha : ∀ t ∈ facts, Holds S a t) : Holds S a (on ps (put s M.says)) := by
  rw [holds_on]
  intro hps
  have := hm (at_ S a s) fun r h => by
    obtain ⟨t, ht, hw⟩ := hr r h
    have := within_sound S a hw (ht.elim (hps t) (ha t))
    unfold Holds at this ⊢
    rwa [eval_image S a hs] at this
  unfold Holds at this ⊢
  rwa [eval_image S a hs]

/-- `idle`: a fact that says nothing. -/
theorem idle_sound (S : Sem U) (a : Asg U) (ps : List Term) :
    Holds S a (on ps (.app .tru [])) := by
  rw [holds_on]; intro _; simp [Holds, eval, evals, S.tru]

/-! ### Each condition is needed

Values are natural numbers, 0 for false. `other 0` says that its argument is
0, `other 1` that it is not, and `other 2` that it is 0 for every value of
variable 0. -/
open Classical in
noncomputable def num : Sem Nat where
  op f gs e := match f, gs with
    | .tru, _ => 1
    | .neg, [g] => if g e = 0 then 1 else 0
    | .both, [g, h] => if g e ≠ 0 ∧ h e ≠ 0 then 1 else 0
    | .imp, [g, h] => if g e ≠ 0 → h e ≠ 0 then 1 else 0
    | .other 0, [g] => if g e = 0 then 1 else 0
    | .other 1, [g] => if g e = 0 then 0 else 1
    | .other 2, [g] => if ∀ x, g (fun v => if v = 0 then x else e v) = 0 then 1 else 0
    | _, _ => 0
  yes n := n ≠ 0
  flat f gs h e e' := by
    split
    case h_7 g =>
      have hg := h g (by simp)
      have : (∀ x, g (fun v => if v = 0 then x else e v) = 0) ↔
          (∀ x, g (fun v => if v = 0 then x else e' v) = 0) :=
        forall_congr' fun x => by rw [hg _ (fun v => if v = 0 then x else e' v)]
      simp only [this]
    case h_3 g k => simp only [h g (by simp) e e', h k (by simp) e e']
    case h_4 g k => simp only [h g (by simp) e e', h k (by simp) e e']
    all_goals first | rfl | (rename_i g; simp only [h g (by simp) e e'])
  tru e := by simp
  neg g e := by by_cases h : g e = 0 <;> simp [h]
  both g h e := by by_cases h1 : g e = 0 <;> by_cases h2 : h e = 0 <;> simp [h1, h2]
  imp g h e := by by_cases h1 : g e = 0 <;> by_cases h2 : h e = 0 <;> simp [h1, h2]

def zero (t : Term) : Term := .app (.other 0) [t]
def some_ (t : Term) : Term := .app (.other 1) [t]
def every (t : Term) : Term := .app (.other 2) [t]

theorem holds_zero (a : Asg Nat) (c : Nat) : Holds num a (zero (.con c)) ↔ a c = 0 := by
  by_cases h : a c = 0 <;> simp [Holds, zero, eval, evals, num, h]
theorem holds_some (a : Asg Nat) (c : Nat) : Holds num a (some_ (.con c)) ↔ a c ≠ 0 := by
  by_cases h : a c = 0 <;> simp [Holds, some_, eval, evals, num, h]

/-- The postconditions, with the call's terms, that no values meet that keep
the caller's old constants as they are: the facts would prove anything. -/
def Broken (K : Contract) (s : Nat → Term) (N : Nat → Prop) : Prop :=
  ∃ a : Asg Nat, ¬ ∃ b : Asg Nat, (∀ c, ¬ N c → b c = a c) ∧
    ∀ q ∈ K.post, Holds num b (put s q)

/-- A result that stands for an old value: `f x` gives 0, so x is 0. -/
theorem new_needed : ∃ K s, Meets num K ∧ K.pre = [] ∧ (∀ c, Closed (s c)) ∧
    (∀ c d v, K.made c → K.made d → s c = .con v → s d = .con v → c = d) ∧
    Broken K s (fun _ => False) := by
  refine ⟨⟨[], [zero (.con 0)], (· = 0)⟩, .con, ?_, rfl, by simp [Closed], ?_, fun _ => 1, ?_⟩
  · intro a _
    refine ⟨fun c => if c = 0 then 0 else a c, by simp_all, ?_⟩
    simp [holds_zero]
  · intro c d v hc hd _ _; exact hc.trans hd.symm
  · rintro ⟨b, hb, h⟩
    have := (holds_zero b 0).1 (by simpa [put, puts, zero] using h (zero (.con 0)) (by simp))
    simp [hb 0] at this

/-- Two results, 0 and not 0, that stand for one new value. -/
theorem apart_needed : ∃ K s, Meets num K ∧ K.pre = [] ∧ (∀ c, Closed (s c)) ∧
    (∀ c, K.made c → ∃ v, s c = .con v ∧ v = 5) ∧ Broken K s (· = 5) := by
  refine ⟨⟨[], [zero (.con 0), some_ (.con 1)], fun c => c = 0 ∨ c = 1⟩, fun _ => .con 5,
    ?_, rfl, by simp [Closed], by simp, fun _ => 0, ?_⟩
  · intro a _
    refine ⟨fun c => if c = 0 then 0 else if c = 1 then 1 else a c, ?_, ?_⟩
    · intro c hc; simp_all
    · simp [holds_zero, holds_some]
  · rintro ⟨b, _, h⟩
    have h0 := (holds_zero b 5).1 (by simpa [put, puts, zero] using h (zero (.con 0)) (by simp))
    have h1 := (holds_some b 5).1 (by simpa [put, puts, some_] using h (some_ (.con 1)) (by simp))
    exact h1 h0

/-- A precondition that was proved, but from the promise itself: each follows
from the other, and neither holds. `fair` in Calls.pia rules it out. -/
theorem pre_needed : ∃ K s, Meets num K ∧ Fits K s (fun _ => False) ∧
    (∀ a, (∀ q ∈ K.post, Holds num a (put s q)) → ∀ r ∈ K.pre, Holds num a (put s r)) ∧
    Broken K s (fun _ => False) := by
  refine ⟨⟨[zero (.con 0)], [zero (.con 0)], fun _ => False⟩, .con, ?_, ?_, fun _ h => h,
    fun _ => 1, ?_⟩
  · intro a h; exact ⟨a, fun _ _ => rfl, h⟩
  · exact ⟨by simp [Closed], by simp [Free], by simp, by simp⟩
  · rintro ⟨b, hb, h⟩
    have := (holds_zero b 0).1 (by simpa [put, puts, zero] using h (zero (.con 0)) (by simp))
    simp [hb 0] at this

/-- An argument that is a quantifier's variable: from x = 0, that every x is. -/
theorem closed_needed : ∃ K s, Meets num K ∧ (∀ c, ¬ K.made c) ∧
    (∀ a, ∀ r ∈ K.pre, Holds num a (put s r)) ∧ Broken K s (fun _ => False) := by
  refine ⟨⟨[zero (.con 0)], [every (.con 0)], fun _ => False⟩, fun _ => .var 0, ?_, by simp, ?_,
    fun _ => 0, ?_⟩
  · intro a h
    refine ⟨a, fun _ _ => rfl, ?_⟩
    have := (holds_zero a 0).1 (h _ (by simp))
    simp [Holds, every, eval, evals, num, this]
  · intro a r hr
    simp only [List.mem_singleton] at hr
    subst hr
    simp [Holds, zero, put, puts, eval, evals, num, default]
  · rintro ⟨b, _, h⟩
    have := h (every (.con 0)) (by simp)
    simp [Holds, every, put, puts, eval, evals, num] at this
    exact absurd (this 1) (by simp)

/-- What a clause asks for left out: from what holds where x is 0, that x is
0. A recursive definition is one, as it holds only where its call's arguments
are in range and meet its precondition. -/
theorem asks_needed : ∃ M : Meaning, Means num M ∧ ∃ a, ¬ Holds num a (put .con M.says) := by
  refine ⟨⟨[zero (.con 0)], zero (.con 0)⟩, fun _ h => h _ (by simp), fun _ => 1, ?_⟩
  simp only [put, puts, zero]
  exact fun h => absurd ((holds_zero _ 0).1 h) (by simp)

end Pia.CallFacts
