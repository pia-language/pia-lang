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
   facts still hold and so does everything the call promises: each promise on
   the path its preconditions were proved on, and what the contract says
   `always`, such as a result's range, on any.
   `on_condition_sound`: a precondition may be one of that path's own
   conditions. `there_before`: a promise that reads nothing the call makes was
   so before it.
4. `chain_sound`: so a run of facts, each step a call's or one that follows
   from those before it, has values that meet it all, and a goal that it
   contradicts is a point that no values reach.
5. `meaning_sound`: a clause that holds of every argument where what it asks
   for does (tools/pia-check/Meaning.pia), with closed terms for its
   constants, follows from facts and conditions that say what it asks for,
   but for what is right in itself, such as that 2 is no greater than 5
   (Literals.lean).
   So it is a `follow` of 4, and a precondition may be proved from it.
   `nested_sound` (tools/pia-check/Nested.pia): and so does a fact that is made
   of such clauses, one under a quantifier too, where the terms put for a
   clause's constants may read its variable, but none that a quantifier of the
   clause's own has there.
   `spans_sound` (tools/pia-check/Spans.pia): or of a number worked out from
   names, by the types of those, and `fitted_sound` (tools/pia-check/Fitted.pia)
   by the type that the code gives a loop's variable.
   `kind_sound` (tools/pia-check/Contents.pia): what such a clause asks of an
   element of an array may be what the type of its elements says, and
   `number_sound`: what it asks of a name for a number what that one's says.
6. `name_sound` and `repeat_sound` (tools/pia-check/Steps.pia): a fact that
   says what a new name is can be met, whatever is true; and what a goal
   proved, from names and from facts that hold, holds though those names are
   not there or have other values. `ranged_sound` and `some_sound`: so can
   one that says which two numbers it is between, and what type the value of an
   `abort` has (tools/pia-check/Exits.pia). `lent_sound`
   (tools/pia-check/Views.pia): so can one that says what each element of a
   new buffer is, as of a view of another. `picked_sound`: and one that says
   that a new name is none of those used. `called_sound`: and one that is only
   the equation of a new name and a term.
7. `entry_sound` (tools/pia-check/Entry.pia): what the goals of a function
   prove, from what its own contract asks for and nothing else, holds at each
   call that meets that. `renamed_sound` (tools/pia-check/Named.pia): and
   where those goals have a name for a part of what it asks for. `cell_sound`: what its contract says of any element
   of a buffer holds of the one at an index that is a closed term.
   `wider_sound` (tools/pia-check/Cells.pia): so does a wider range, which is
   how 5 meets what a clause asks of a loaded argument.
8. `law_sound` (tools/pia-check/Laws.pia): an axiom, which names no constant,
   holds in every goal if it holds at all.
9. `loop_sound` (tools/pia-check/Loops.pia): what a loop's goals prove of the
   values it starts with, and of those an iteration leaves, holds at each
   iteration, and `leave_sound`: of the values after the loop. `told_sound`:
   so it does where the invariant has a name for what a call in it returned.
   `opened_sound`: and where a goal says it of each value of a variable, on a
   condition that asks for less.
   `looser_sound`: and where the goals ask for less under conditions that
   always hold, one quantifier within another.
   `guarded_sound`: and where the goals ask first whether a shift is in range,
   which their facts say.
   `needless_sound`: a goal that asks for something under conditions that
   the facts give proves it without them, and `eased_sound`
   (tools/pia-check/Calls.pia): so it does under a quantifier.
   `exit_sound` (tools/pia-check/Exits.pia): what piac says of the loop's
   variable there can be met, whatever is true (`capped_bits`, and that it is
   needed, `capped_needed`), `exit_by_sound` of steps that
   are not 1, by `step_bits`. `end_sound`
   (tools/pia-check/Ends.pia): the condition that a `while` loop ended by is
   not so there, of the values it left.
   `at_most_sound` (tools/pia-check/Ranges.pia): what the facts of a goal say
   of a value's range, on its path, holds, which is how a loop keeps a value
   in one when no goal asks for that. `carried_sound`
   (tools/pia-check/Carried.pia): so does the range of a value that no
   invariant names, by the facts before the loop and at an iteration's end. `sized_sound`
   (tools/pia-check/Sizes.pia): so does a range that a sum, a shift or a mask
   keeps to, as Sizes.lean says. `filled_sound`
   (tools/pia-check/Elements.pia): so does what they say of the elements of a
   buffer, by what was stored there. `led_sound`: so does what they say of
   where a loop starts and ends, of the loop's variable.
10. `borne_sound` (tools/pia-check/Promises.pia): what the calls of a function
   assume that it `ensures` is what its own goals prove, with what it gives
   back for the constants that stand for that, so `Meets` holds.
   `follows_sound`: a goal may ask first, under a quantifier too, for what is
   always so of an element of a buffer. `echoed_sound`: the contract may name
   what a function gives that this one passes its parameters on to.
   `clamped_sound`: it may have an element only where that is in its type's
   range. `code_sound` (tools/pia-check/Returns.pia): what the code gives has no goal.
   `given_sound`
   (tools/pia-check/Given.pia): and it holds of the caller's values, where the
   two sides have what the core file says that each constant is, one side at
   least all that it says (`given_each`, `given_same`, `each_needed`).
11. `new_needed`, `apart_needed`, `pre_needed` and `closed_needed`: leave out
   that what the call makes is new, that two things it makes have two names,
   that the preconditions were proved without the promise, or that the terms
   put for constants are closed, and a false fact gets in. `asks_needed` says
   the same of what a clause of 5 asks for, `once_needed` of a name given two
   values, `clear_needed` of a repeated claim that reads a name,
   `entry_needed` of a body that assumes more than its contract asks for,
   `bare_needed` of an axiom that names a constant, `one_needed` of a loop
   that takes steps of two up to the greatest number there is, `flat_needed` of a clause with a quantifier that
   is given a term with the variable it binds, and `left_needed`,
   `kept_needed` and `lead_needed` of an invariant that no goal proved after an
   iteration, that reads a constant whose changes the rule does not see, or
   that was proved on entry on another path, `unsaid_needed` of a constant
   that a call gives a value and the loop is taken to, `still_needed` of
   one that an iteration made and the loop is taken to leave as it is,
   `turned_needed` of one whose first value and value after a round are those
   of another loop, and `own_needed` of a contract that has another term for a parameter.

What it takes as given: that a contract's terms say what its source does, that
the callee's goals prove them (`Meets`, which `borne_sound` gives for the
`ensures` that Promises.pia finds met), that a loop starts with the values
in its goals on entry, which read nothing that it changes, and goes on from the
ones in its goals after an iteration (`Reached`), that a `while` loop goes on by the
condition the file has for it, over the constants it lists, that what piac says of a function in
a specification is true of it (`Means`) and binds the variables it reads
(`Scoped`), that some value of the sorts and
functions of a theory meets its axioms, which is what its model proves, and that each constant is one row of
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
  always : List Term
  made : Nat → Prop   -- the constants for results and for buffers after

/-- What the callee's goals and its types prove: whatever the arguments are
there are values for what it makes that meet what it `always` says, as a result
has its type's range, and that meet the postconditions where the arguments meet
the preconditions. -/
def Meets (S : Sem U) (K : Contract) : Prop :=
  ∀ a : Asg U, ∃ b : Asg U, (∀ c, ¬ K.made c → b c = a c) ∧ (∀ q ∈ K.always, Holds S b q) ∧
    ((∀ r ∈ K.pre, Holds S b r) → ∀ q ∈ K.post, Holds S b q)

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
      (∀ ps, ∀ q ∈ K.always, Holds S b (on ps (put s q))) ∧
      ∀ ps q, Promise S K s before ps q → Holds S b (on ps (put s q)) := by
  classical
  obtain ⟨m, hold, halways, hpost⟩ := hm (at_ S a s)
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
  have himage : ∀ t, Holds S b (put s t) ↔ Holds S m t := by
    intro t; unfold Holds; rw [eval_image S b hf.closed, hat]
  have hbb : before b := hb a b (fun c hc => (hba c hc).symm) ha
  refine ⟨b, hba, hbb, ?_, ?_⟩
  · intro ps q hq
    rw [holds_on]
    intro _
    exact (himage q).2 (halways q hq)
  · intro ps q h
    rw [holds_on]
    intro hps
    exact (himage q).2 (hpost (fun r hr =>
      (himage r).1 ((holds_on S b _ ps).1 (h.pre r hr b hbb) hps)) q h.post)

/-- `on_condition` in Calls.pia: a precondition that is one of the promise's own
conditions, or that one of them joins to more, is held on their path whatever was
proved before, which is what `Promise.pre` asks. -/
theorem on_condition_sound (S : Sem U) (a : Asg U) {ps : List Term} {p q : Term} (hp : p ∈ ps)
    (h : Holds S a p → Holds S a q) : Holds S a (on ps q) :=
  (holds_on S a _ _).2 fun hs => h (hs p hp)

/-- What a call says of a constant that was there before it: it holds of the
value that had already (`promise_sound` changes none but what the call makes),
so a loop may change that constant (`quiet` in Loops.pia). -/
theorem there_before (S : Sem U) {K : Contract} {s : Nat → Term} {N : Nat → Prop}
    {before : Asg U → Prop} (hm : Meets S K) (hf : Fits K s N)
    (hb : ∀ a b, (∀ c, ¬ N c → a c = b c) → before a → before b)
    (a : Asg U) (ha : before a) {ps : List Term} {q : Term} (h : Promise S K s before ps q)
    (hq : Free N (on ps (put s q))) : Holds S a (on ps (put s q)) := by
  obtain ⟨b, hba, _, _, hp⟩ := promise_sound S hm hf hb a ha
  have := hp ps q h
  unfold Holds at *
  rwa [eval_free S hba _ hq] at this

/-- What the comparisons and sums in piac's facts on a loop's variable mean.
`lt` may be any relation: the rule reads it only as one condition and its
opposite. `exit_bits` shows the rest of a bit-vector's operators. -/
structure Counts (S : Sem U) (lt ge eq add minus rem one zero : Op) : Prop where
  same : ∀ g h e, S.yes (S.op eq [g, h] e) ↔ g e = h e
  least : ∀ g h e, g e = h e → S.yes (S.op ge [g, h] e)
  near : ∀ g h e, g e = h e →
    S.yes (S.op lt [S.op add [g, S.op minus [h]], S.op one []] e)
  whole : ∀ g e, S.op rem [g, S.op one []] e = S.op zero [] e
  swap : ∀ g h j e, g e = h e → S.yes (S.op lt [h, j] e) → S.yes (S.op lt [g, j] e)

/-- What piac says of k, the variable of a loop from lo to hi by ones, after
it: `leaves` in Exits.pia. `short` is what it says where hi may be below 0. -/
inductive Leaves (lt ge eq add minus rem one zero : Op) (free : Prop) (k : Nat) (lo hi : Term) : Term → Prop where
  | stays : Leaves lt ge eq add minus rem one zero free k lo hi
      (.app .imp [.app .neg [.app lt [lo, hi]], .app eq [.con k, lo]])
  | ends {x} : Leaves lt ge eq add minus rem one zero free k lo hi
      (.app .imp [.app lt [lo, hi], .app .both [.app .both [.app ge [.con k, hi],
        .app lt [.app add [.con k, .app minus [hi]], .app one []]],
        .app eq [.app rem [x, .app one []], .app zero []]]])
  | short {x} (_ : free) : Leaves lt ge eq add minus rem one zero free k lo hi
      (.app .imp [.app lt [lo, hi], .app .both [.app .both [.app ge [.con k, hi],
        .app lt [.con k, .app add [hi, .app one []]]],
        .app eq [.app rem [x, .app one []], .app zero []]]])
  | under {p t} : Leaves lt ge eq add minus rem one zero free k lo hi t →
      Leaves lt ge eq add minus rem one zero free k lo hi (.app .imp [p, t])

/-- `left`: when lo, hi and the facts before do not read k, it has a value
that meets all of this at once, whatever is true: hi where lo is less, and
lo where not. Where `free`, the facts say that hi is less than one more. -/
theorem exit_sound (S : Sem U) {G : Asg U → Prop} {free : Prop} {k : Nat} {lo hi : Term}
    {lt ge eq add minus rem one zero : Op} (hS : Counts S lt ge eq add minus rem one zero)
    (hlo : Free (· = k) lo) (hhi : Free (· = k) hi)
    (capped : free → ∀ a, G a → Holds S a (.app lt [hi, .app add [hi, .app one []]]))
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧
      ∀ t, Leaves lt ge eq add minus rem one zero free k lo hi t → Holds S b t := by
  classical
  let v : U := if Holds S a (.app lt [lo, hi]) then eval S a hi (fun _ => default)
    else eval S a lo (fun _ => default)
  let b : Asg U := fun c => if c = k then v else a c
  have hba : ∀ c, c ≠ k → b c = a c := fun c hc => by simp [b, hc]
  have elo : eval S b lo = eval S a lo := eval_free S (N := (· = k)) hba lo hlo
  have ehi : eval S b hi = eval S a hi := eval_free S (N := (· = k)) hba hi hhi
  have hlt : Holds S b (.app lt [lo, hi]) ↔ Holds S a (.app lt [lo, hi]) := by
    simp only [Holds, eval, evals, elo, ehi]
  have hk : b k = v := by simp [b]
  refine ⟨b, hba, hb a b (fun c hc => (hba c hc).symm) ha, fun t ht => ?_⟩
  induction ht with
  | stays =>
      unfold Holds; simp only [eval, evals]
      rw [S.imp, S.neg, hS.same]
      intro h
      have h' : ¬ Holds S a (.app lt [lo, hi]) := fun g => h (by simpa [Holds, eval, evals] using hlt.2 g)
      rw [hk, elo]; simp [v, h']
  | ends =>
      unfold Holds; simp only [eval, evals]
      rw [S.imp, S.both, S.both, hS.same]
      intro h
      have h' : Holds S a (.app lt [lo, hi]) := hlt.1 (by simpa [Holds, eval, evals] using h)
      have e : b k = eval S b hi (fun _ => default) := by rw [hk, ehi]; simp [v, h']
      exact ⟨⟨hS.least _ _ _ e, hS.near _ _ _ e⟩, hS.whole _ _⟩
  | short hf =>
      have up : Holds S b (.app lt [hi, .app add [hi, .app one []]]) :=
        capped hf b (hb a b (fun c hc => (hba c hc).symm) ha)
      unfold Holds at up ⊢; simp only [eval, evals] at up ⊢
      rw [S.imp, S.both, S.both, hS.same]
      intro h
      have h' : Holds S a (.app lt [lo, hi]) := hlt.1 (by simpa [Holds, eval, evals] using h)
      have e : b k = eval S b hi (fun _ => default) := by rw [hk, ehi]; simp [v, h']
      exact ⟨⟨hS.least _ _ _ e, hS.swap _ _ _ _ e up⟩, hS.whole _ _⟩
  | under _ ih =>
      unfold Holds at ih ⊢; simp only [eval, evals]
      rw [S.imp]
      exact fun _ => ih

/-- What `Counts` asks, of a bit-vector's operators at any width over 1. -/
theorem exit_bits {w : Nat} (hw : 1 < w) (h x : BitVec w) :
    h.sle h = true ∧ (h + -h).slt 1#w = true ∧ x.srem 1#w = 0#w := by
  refine ⟨by simp [BitVec.sle], ?_, ?_⟩
  · have h0 : h + -h = 0#w := by rw [BitVec.add_comm]; exact BitVec.add_left_neg h
    rw [h0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_one hw]; decide
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, BitVec.toInt_one hw]; simp

/-- What `capped` is for: a number of 68 bits or more that is below 7 times 2 to
the 64 is less than one more. -/
theorem capped_bits {w : Nat} (hw : 68 ≤ w) (h : BitVec w) (top : h.toInt < 7 * 2 ^ 64) :
    h.slt (h + 1#w) = true := by
  have hp : (2 : Int) ^ 68 ≤ ((2 ^ w : Nat) : Int) := by
    have : (2 : Nat) ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    exact_mod_cast this
  have low := BitVec.le_toInt h
  have e : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    simp [Int.pow_succ, Int.mul_comm]
  have hq : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_add, BitVec.toInt_one (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- And the greatest number there is is not: no k is no less than it and less
than one more. -/
theorem capped_needed : ∃ hi : BitVec 8, (0#8).slt hi = true ∧
    ∀ k : BitVec 8, ¬ (hi.sle k = true ∧ k.slt (hi + 1#8) = true) :=
  ⟨127#8, by decide, by decide⟩

/-- `met`: after a loop from 0 to hi by ones, where hi is no less than 0, the
variable is hi, by the two facts that say what it is and the one that says
that. -/
theorem met_sound (S : Sem U) {k : Nat} {hi : Term} {le lt ge eq add minus rem one zero : Op}
    (hS : Counts S lt ge eq add minus rem one zero)
    (top : ∀ z h e, ¬ S.yes (S.op lt [z, h] e) → S.yes (S.op le [z, h] e) → z e = h e)
    (meet : ∀ g h e, S.yes (S.op ge [g, h] e) → S.yes (S.op lt [S.op add [g, S.op minus [h]], S.op one []] e) →
      S.yes (S.op le [S.op zero [], h] e) → g e = h e)
    (meet' : ∀ g h e, S.yes (S.op ge [g, h] e) → S.yes (S.op lt [g, S.op add [h, S.op one []]] e) → g e = h e)
    {x r near : Term} (a : Asg U)
    (form : near = .app lt [.app add [.con k, .app minus [hi]], .app one []] ∨
      near = .app lt [.con k, .app add [hi, .app one []]])
    (stays : Holds S a (.app .imp [.app .neg [.app lt [.app zero [], hi]], .app eq [.con k, .app zero []]]))
    (ends : Holds S a (.app .imp [.app lt [.app zero [], hi], .app .both [.app .both [.app ge [.con k, hi],
      near], .app eq [.app rem [x, .app one []], .app zero []]]]))
    (floor : Holds S a (.app .both [.app le [.app zero [], hi], r])) :
    Holds S a (.app eq [.con k, hi]) := by
  unfold Holds at *
  rcases form with rfl | rfl <;> simp only [eval, evals, S.imp, S.neg, S.both, hS.same] at * <;>
    by_cases h : S.yes (S.op lt [S.op zero [], eval S a hi] fun _ => default)
  · exact meet _ _ _ (ends h).1.1 (ends h).1.2 floor.1
  · exact (stays h).trans (top _ _ _ h floor.1)
  · exact meet' _ _ _ (ends h).1.1 (ends h).1.2
  · exact (stays h).trans (top _ _ _ h floor.1)

/-- What `met_sound` asks, of a bit-vector's operators. -/
theorem met_bits {w : Nat} (hw : 1 < w) (g h : BitVec w) (h0 : (0#w).sle h = true) :
    ((0#w).slt h = false → 0#w = h) ∧
    (h.sle g = true → (g + -h).slt 1#w = true → g = h) := by
  have e1 := BitVec.toInt_one hw
  have b1 := BitVec.toInt_lt (x := g)
  have hp : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    simp [Int.pow_succ, Int.mul_comm]
  have hq : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  rw [BitVec.sle_iff_toInt_le, BitVec.toInt_zero] at h0
  refine ⟨fun n => ?_, fun hg hl => ?_⟩
  · apply BitVec.eq_of_toInt_eq
    have : ¬ (0#w).slt h = true := by simp [n]
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero] at this
    rw [BitVec.toInt_zero]; omega
  · rw [BitVec.sle_iff_toInt_le] at hg
    rw [← BitVec.sub_eq_add_neg, BitVec.slt_iff_toInt_lt, e1, BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)] at hl
    apply BitVec.eq_of_toInt_eq; omega

/-- And of the other form, whatever h is. -/
theorem met_short_bits {w : Nat} (hw : 1 < w) (g h : BitVec w) (hg : h.sle g = true)
    (hl : g.slt (h + 1#w) = true) : g = h := by
  have e1 := BitVec.toInt_one hw
  have b1 := BitVec.toInt_lt (x := h)
  have b2 := BitVec.le_toInt h
  have b3 := BitVec.le_toInt g
  have hp : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    simp [Int.pow_succ, Int.mul_comm]
  have hq : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  rw [BitVec.sle_iff_toInt_le] at hg
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_add, e1] at hl
  apply BitVec.eq_of_toInt_eq
  by_cases c : h.toInt + 1 < 2 ^ (w - 1)
  · rw [Int.bmod_eq_of_le (by omega) (by omega)] at hl; omega
  · have : (h.toInt + 1).bmod (2 ^ w) = h.toInt + 1 - (2 ^ w : Nat) := by
      rw [← Int.sub_bmod_right, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-- Without the third fact there may be another: of four bits, 0 less -8 is
-8, which is less than 1, though 0 is not -8. -/
theorem floor_needed : ∃ g h : BitVec 4, h.sle g = true ∧ (g + -h).slt 1#4 = true ∧ g ≠ h :=
  ⟨0#4, 8#4, by decide, by decide, by decide⟩

/-- With a step of two there may be no such value: the end is the greatest
number there is, and the steps go past it. -/
theorem one_needed : ∃ hi : BitVec 8, (0#8).slt hi = true ∧
    ∀ k : BitVec 8, ¬ (hi.sle k = true ∧ (k + -hi).slt 2#8 = true ∧ k.srem 2#8 = 0#8) :=
  ⟨127#8, by decide, by decide⟩

/-- What piac says of k, the variable of a loop from lo to hi by steps of d. -/
inductive LeavesBy (lt ge eq add minus rem zero : Op) (k : Nat) (lo hi d : Term) : Term → Prop where
  | stays : LeavesBy lt ge eq add minus rem zero k lo hi d
      (.app .imp [.app .neg [.app lt [lo, hi]], .app eq [.con k, lo]])
  | ends : LeavesBy lt ge eq add minus rem zero k lo hi d
      (.app .imp [.app lt [lo, hi], .app .both [.app .both [.app ge [.con k, hi],
        .app lt [.app add [.con k, .app minus [hi]], d]],
        .app eq [.app rem [.app add [.con k, .app minus [lo]], d], .app zero []]]])
  | under {p t} : LeavesBy lt ge eq add minus rem zero k lo hi d t →
      LeavesBy lt ge eq add minus rem zero k lo hi d (.app .imp [p, t])

/-- x is where a loop from l to h by steps of d stops: no less than h, less than
d past it, and a whole number of steps from l. -/
def Stops (S : Sem U) (lt ge add minus rem zero : Op) (l h d x : U) : Prop :=
  ∀ e : Env U, ∀ k lo hi st : Env U → U, k e = x → lo e = l → hi e = h → st e = d →
    S.yes (S.op ge [k, hi] e) ∧ S.yes (S.op lt [S.op add [k, S.op minus [hi]], st] e) ∧
      S.op rem [S.op add [k, S.op minus [lo]], st] e = S.op zero [] e

/-- `left`, of a loop by steps of d, a literal: when there is a number where such
a loop stops, which `room` is for (`step_bits`), k can be that, or lo where the
loop does not run. -/
theorem exit_by_sound (S : Sem U) {G : Asg U → Prop} {k : Nat} {lo hi d : Term}
    {lt ge eq add minus rem zero : Op} (same : ∀ g h e, S.yes (S.op eq [g, h] e) ↔ g e = h e)
    (hlo : Free (· = k) lo) (hhi : Free (· = k) hi) (hd : Free (· = k) d)
    (room : ∀ a, G a → Holds S a (.app lt [lo, hi]) → ∃ x, Stops S lt ge add minus rem zero
      (eval S a lo fun _ => default) (eval S a hi fun _ => default) (eval S a d fun _ => default) x)
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧
      ∀ t, LeavesBy lt ge eq add minus rem zero k lo hi d t → Holds S b t := by
  classical
  have pick : ∃ x, (¬ Holds S a (.app lt [lo, hi]) → x = eval S a lo fun _ => default) ∧
      (Holds S a (.app lt [lo, hi]) → Stops S lt ge add minus rem zero (eval S a lo fun _ => default)
        (eval S a hi fun _ => default) (eval S a d fun _ => default) x) := by
    by_cases h : Holds S a (.app lt [lo, hi])
    · obtain ⟨x, hx⟩ := room a ha h
      exact ⟨x, fun n => absurd h n, fun _ => hx⟩
    · exact ⟨_, fun _ => rfl, fun y => absurd y h⟩
  obtain ⟨v, hstay, hstop⟩ := pick
  let b : Asg U := fun c => if c = k then v else a c
  have hba : ∀ c, c ≠ k → b c = a c := fun c hc => by simp [b, hc]
  have elo : eval S b lo = eval S a lo := eval_free S (N := (· = k)) hba lo hlo
  have ehi : eval S b hi = eval S a hi := eval_free S (N := (· = k)) hba hi hhi
  have ed : eval S b d = eval S a d := eval_free S (N := (· = k)) hba d hd
  have hlt : Holds S b (.app lt [lo, hi]) ↔ Holds S a (.app lt [lo, hi]) := by
    simp only [Holds, eval, evals, elo, ehi]
  have hk : b k = v := by simp [b]
  refine ⟨b, hba, hb a b (fun c hc => (hba c hc).symm) ha, fun t ht => ?_⟩
  induction ht with
  | stays =>
      unfold Holds; simp only [eval, evals]
      rw [S.imp, S.neg, same]
      intro h
      have h' : ¬ Holds S a (.app lt [lo, hi]) := fun g => h (by simpa [Holds, eval, evals] using hlt.2 g)
      rw [hk, elo]; exact hstay h'
  | ends =>
      unfold Holds; simp only [eval, evals]
      rw [S.imp, S.both, S.both, same]
      intro h
      have h' : Holds S a (.app lt [lo, hi]) := hlt.1 (by simpa [Holds, eval, evals] using h)
      have := hstop h' (fun _ => default) (fun _ => b k) (eval S b lo) (eval S b hi) (eval S b d)
        hk (by rw [elo]) (by rw [ehi]) (by rw [ed])
      exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  | under _ ih =>
      unfold Holds at ih ⊢; simp only [eval, evals]
      rw [S.imp]
      exact fun _ => ih

/-- There is such a number of 68 bits or more, where both ends have no sign and
are below 2 to the 66, and the step is below 2 to the 64 and not 0. -/
theorem step_bits {w : Nat} (hw : 68 ≤ w) (lo hi d : BitVec w) (l0 : 0 ≤ lo.toInt) (h0 : 0 ≤ hi.toInt)
    (hl : lo.toInt < 2 ^ 66) (hh : hi.toInt < 2 ^ 66) (d0 : 0 < d.toInt) (hd : d.toInt < 2 ^ 64)
    (lt : lo.slt hi = true) :
    ∃ x : BitVec w, hi.sle x = true ∧ (x + -hi).slt d = true ∧ (x + -lo).srem d = 0#w := by
  rw [BitVec.slt_iff_toInt_lt] at lt
  have hp : (2 : Int) ^ 68 ≤ ((2 ^ w : Nat) : Int) := by
    have : (2 : Nat) ^ 68 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    exact_mod_cast this
  let n : Int := (hi.toInt - lo.toInt + d.toInt - 1) / d.toInt
  have e1 : d.toInt * n ≤ hi.toInt - lo.toInt + d.toInt - 1 := Int.mul_ediv_self_le (by omega)
  have e2 : hi.toInt - lo.toInt + d.toInt - 1 < d.toInt * n + d.toInt := by
    have := Int.lt_mul_ediv_self_add (x := hi.toInt - lo.toInt + d.toInt - 1) d0
    exact this
  let m : Int := d.toInt * n
  have e1' : m ≤ hi.toInt - lo.toInt + d.toInt - 1 := e1
  have e2' : hi.toInt - lo.toInt + d.toInt - 1 < m + d.toInt := e2
  have small : ∀ z : Int, 0 ≤ z → z < 2 ^ 67 → (z.bmod (2 ^ w)) = z := fun z a b =>
    Int.bmod_eq_of_le (by omega) (by omega)
  have hx : (BitVec.ofInt w (lo.toInt + m)).toInt = lo.toInt + m := by
    rw [BitVec.toInt_ofInt]; exact small _ (by omega) (by omega)
  refine ⟨BitVec.ofInt w (lo.toInt + m), ?_, ?_, ?_⟩
  · rw [BitVec.sle_iff_toInt_le, hx]; omega
  · rw [← BitVec.sub_eq_add_neg, BitVec.slt_iff_toInt_lt, BitVec.toInt_sub, hx, small _ (by omega) (by omega)]; omega
  · apply BitVec.eq_of_toInt_eq
    rw [← BitVec.sub_eq_add_neg, BitVec.toInt_srem, BitVec.toInt_sub, hx, small _ (by omega) (by omega), BitVec.toInt_zero]
    have : lo.toInt + m - lo.toInt = d.toInt * n := by show lo.toInt + d.toInt * n - lo.toInt = _; omega
    rw [this]; exact Int.mul_tmod_right _ _

/-- The variables' values, but x for variable v. -/
def Env.at (e : Env U) (v : Nat) (x : U) : Env U := fun w => if w = v then x else e w

/-- `sel` reads an element of a buffer, `eq` says that two values are one, and
`all` that its body holds at each index, which `I` holds of. A buffer can have
any elements: for each way to give the indices values, one has those. -/
structure Buffers (S : Sem U) (sel eq all : Op) (I : U → Prop) : Prop where
  any : ∀ f : U → U, ∃ u, ∀ g h e, g e = u → I (h e) → S.op sel [g, h] e = f (h e)
  same : ∀ g h e, g e = h e → S.yes (S.op eq [g, h] e)
  each : ∀ v g e, (∀ x, I x → S.yes (g (e.at v x))) → S.yes (S.op all [fun e => e v, g] e)

/-- `lent`: at each index that p holds of, the element of k is what t is. -/
def Lent (sel eq all : Op) (k v : Nat) (p t : Term) : Term :=
  .app all [.var v, .app .imp [p, .app eq [.app sel [.con k, .var v], t]]]

/-- `picked`: k is none of the names that t has as used. -/
def Picked (no sel : Op) (k : Nat) (t : Term) : Term := .app no [.app sel [t, .con k]]

/-- Some name is not used in u, which `used` has as an array of bools: only
finitely many ever are, and `int_needed` in Contract.lean says that one is left. -/
def Unused (S : Sem U) (no sel : Op) (used : U) : Prop :=
  ∃ n, ∀ g h e, g e = used → h e = n → S.yes (S.op no [fun e => S.op sel [g, h] e] e)

/-- The facts of a function as its operations add them: `follow` adds what
every set of values that meets the facts so far meets, as a proved goal does,
and `call` everything one call promises. -/
inductive Chain (S : Sem U) : (Asg U → Prop) → (Asg U → Prop) → Prop where
  | nil {F : Asg U → Prop} : Chain S F F
  | follow {F G Q : Asg U → Prop} : Chain S F G → (∀ a, G a → Q a) → Chain S F (fun a => G a ∧ Q a)
  | call {F G : Asg U → Prop} {K s} {N : Nat → Prop} : Chain S F G → Meets S K → Fits K s N →
      (∀ a b, (∀ c, ¬ N c → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ (∀ ps, ∀ q ∈ K.always, Holds S a (on ps (put s q))) ∧
        ∀ ps q, Promise S K s G ps q → Holds S a (on ps (put s q)))
  | name {F G : Asg U → Prop} {k : Nat} {e : Term} : Chain S F G → Free (· = k) e →
      (∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ a k = eval S a e (fun _ => default))
  | some {F G Q : Asg U → Prop} {k : Nat} {e : Term} : Chain S F G → Free (· = k) e →
      (∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) →
      (∀ a, a k = eval S a e (fun _ => default) → Q a) → Chain S F (fun a => G a ∧ Q a)
  | exit {F G : Asg U → Prop} {free : Prop} {k : Nat} {lo hi : Term} {lt ge eq add minus rem one zero : Op} :
      Chain S F G → Counts S lt ge eq add minus rem one zero → Free (· = k) lo → Free (· = k) hi →
      (free → ∀ a, G a → Holds S a (.app lt [hi, .app add [hi, .app one []]])) →
      (∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ ∀ t, Leaves lt ge eq add minus rem one zero free k lo hi t → Holds S a t)
  | exit_by {F G : Asg U → Prop} {k : Nat} {lo hi d : Term} {lt ge eq add minus rem zero : Op} :
      Chain S F G → (∀ g h e, S.yes (S.op eq [g, h] e) ↔ g e = h e) →
      Free (· = k) lo → Free (· = k) hi → Free (· = k) d →
      (∀ a, G a → Holds S a (.app lt [lo, hi]) → ∃ x, Stops S lt ge add minus rem zero
        (eval S a lo fun _ => default) (eval S a hi fun _ => default) (eval S a d fun _ => default) x) →
      (∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ ∀ t, LeavesBy lt ge eq add minus rem zero k lo hi d t → Holds S a t)
  | lent {F G : Asg U → Prop} {k v : Nat} {p t : Term} {sel eq all : Op} {I : U → Prop} :
      Chain S F G → Buffers S sel eq all I → Free (· = k) t →
      (∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ Holds S a (Lent sel eq all k v p t))
  | picked {F G : Asg U → Prop} {k : Nat} {t : Term} {no sel : Op} :
      Chain S F G → Free (· = k) t → (∀ a, G a → Unused S no sel (eval S a t (fun _ => default))) →
      (∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) →
      Chain S F (fun a => G a ∧ Holds S a (Picked no sel k t))

/-- `lent` (tools/pia-check/Views.pia): a buffer that no fact before reads can
have the elements that a term says, at each index, when that does not read the
buffer either: a view has those of the buffer it is a part of. -/
theorem lent_sound (S : Sem U) {sel eq all : Op} {I : U → Prop} (hS : Buffers S sel eq all I)
    {G : Asg U → Prop} {k v : Nat} {p t : Term} (ht : Free (· = k) t)
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧ Holds S b (Lent sel eq all k v p t) := by
  classical
  let e0 : Env U := fun _ => default
  obtain ⟨u, hu⟩ := hS.any fun x => eval S a t (e0.at v x)
  let b : Asg U := fun c => if c = k then u else a c
  have hba : ∀ c, c ≠ k → b c = a c := fun c hc => by simp [b, hc]
  refine ⟨b, hba, hb a b (fun c hc => (hba c hc).symm) ha, ?_⟩
  simp only [Holds, Lent, eval, evals]
  refine hS.each v _ _ fun x hx => ?_
  rw [S.imp]
  intro _
  refine hS.same _ _ _ ?_
  have hv : (e0.at v x) v = x := by simp [Env.at]
  rw [hu _ _ (e0.at v x) (by simp [b]) (by simpa [hv] using hx),
    eval_free S (N := (· = k)) (a := b) (b := a) hba t ht]
  simp only [hv]; rfl

/-- `picked` (tools/pia-check/Views.pia): a name that no fact before reads can be
one that is not used, where the names used do not read it either. -/
theorem picked_sound (S : Sem U) {G : Asg U → Prop} {k : Nat} {t : Term} {no sel : Op}
    (ht : Free (· = k) t) (hu : ∀ a, G a → Unused S no sel (eval S a t (fun _ => default)))
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧ Holds S b (Picked no sel k t) := by
  classical
  obtain ⟨n, hn⟩ := hu a ha
  let b : Asg U := fun c => if c = k then n else a c
  have hba : ∀ c, c ≠ k → b c = a c := fun c hc => by simp [b, hc]
  refine ⟨b, hba, hb a b (fun c hc => (hba c hc).symm) ha, ?_⟩
  simp only [Holds, Picked, eval, evals]
  exact hn _ _ _ (congrFun (eval_free S (N := (· = k)) (a := b) (b := a) hba t ht) _) (by simp [b])

/-- `named`: a name that no fact before it reads can have the value of a term
that does not read it either. -/
theorem name_sound (S : Sem U) {G : Asg U → Prop} {k : Nat} {e : Term} (he : Free (· = k) e)
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧ b k = eval S b e (fun _ => default) := by
  classical
  let b : Asg U := fun c => if c = k then eval S a e (fun _ => default) else a c
  have hba : ∀ c, c ≠ k → b c = a c := fun c hc => by simp [b, hc]
  refine ⟨b, hba, hb a b (fun c hc => (hba c hc).symm) ha, ?_⟩
  rw [eval_free S (N := (· = k)) (a := b) (b := a) hba e he]
  simp [b]

/-- `dealt` (tools/pia-check/Views.pia), of a fact that is an equation. -/
theorem called_sound (S : Sem U) {eq : Op} (same : ∀ f g e, f e = g e → S.yes (S.op eq [f, g] e))
    {G : Asg U → Prop} {k : Nat} {t : Term} (ht : Free (· = k) t)
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧ Holds S b (.app eq [.con k, t]) := by
  obtain ⟨b, hba, hG, hk⟩ := name_sound S ht hb a ha
  refine ⟨b, hba, hG, ?_⟩
  simp only [Holds, eval, evals]
  exact same _ _ _ hk

/-- `ranged` (tools/pia-check/Literals.pia): k is no less than lo and no greater
than hi, two numbers of which the first is no greater. So it is when it has the
value of the first. -/
theorem ranged_sound (S : Sem U) {le : Op}
    (cong : ∀ g g' h h' e, g e = g' e → h e = h' e → S.op le [g, h] e = S.op le [g', h'] e)
    (a : Asg U) {k : Nat} {lo hi : Term} (least : Holds S a (.app le [lo, lo]))
    (h : Holds S a (.app le [lo, hi])) (hk : a k = eval S a lo (fun _ => default)) :
    Holds S a (.app .both [.app le [lo, .con k], .app le [.con k, hi]]) := by
  unfold Holds at *
  simp only [eval, evals, S.both] at *
  constructor
  · rwa [cong _ _ _ (fun e => eval S a lo e) _ rfl hk]
  · rwa [cong _ (fun e => eval S a lo e) _ _ _ hk rfl]

/-- `named`, of such a range, and `void` (tools/pia-check/Exits.pia): what a
value of k makes so, as ranged_sound says the first number does, can be met
where nothing before reads k. -/
theorem some_sound (S : Sem U) {G Q : Asg U → Prop} {k : Nat} {e : Term} (he : Free (· = k) e)
    (hb : ∀ a b, (∀ c, c ≠ k → a c = b c) → G a → G b)
    (hq : ∀ a, a k = eval S a e (fun _ => default) → Q a) (a : Asg U) (ha : G a) :
    ∃ b : Asg U, (∀ c, c ≠ k → b c = a c) ∧ G b ∧ Q b := by
  obtain ⟨b, h, hG, hk⟩ := name_sound S he hb a ha
  exact ⟨b, h, hG, hq b hk⟩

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
  | name _ he hb ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hk⟩ := name_sound S he hb a ha
      exact ⟨b, hG, hk⟩
  | some _ he hb hq ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hk⟩ := some_sound S he hb hq a ha
      exact ⟨b, hG, hk⟩
  | exit _ hS hlo hhi cap hb ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hk⟩ := exit_sound S hS hlo hhi cap hb a ha
      exact ⟨b, hG, hk⟩
  | exit_by _ hs hlo hhi hd room hb ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hk⟩ := exit_by_sound S hs hlo hhi hd room hb a ha
      exact ⟨b, hG, hk⟩
  | lent _ hS ht hb ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hk⟩ := lent_sound S hS ht hb a ha
      exact ⟨b, hG, hk⟩
  | picked _ ht hu hb ih =>
      intro hF; obtain ⟨a, ha⟩ := ih hF
      obtain ⟨b, _, hG, hk⟩ := picked_sound S ht hu hb a ha
      exact ⟨b, hG, hk⟩

/-- `lent`, where the term reads the buffer it is said of: no buffer of one
element has the opposite of its own. -/
theorem lent_needed : ∃ f : Bool → Bool, ¬ ∃ u : Bool, u = f u := ⟨not, by decide⟩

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

/-- `had`: t is a part of a condition or of a fact before, or is right whatever
the constants are, or joins two that are had. Meaning.pia takes as right that
one literal is no greater than another (`under_sound` in Literals.lean). -/
inductive Had (S : Sem U) (known : List Term) : Term → Prop where
  | part {t z} : t ∈ known → Within t z → Had S known z
  | right {z} : (∀ a, Holds S a z) → Had S known z
  | both {g h} : Had S known g → Had S known h → Had S known (.app .both [g, h])

theorem had_sound (S : Sem U) (a : Asg U) {known : List Term} {z : Term} (h : Had S known z)
    (ha : ∀ t ∈ known, Holds S a t) : Holds S a z := by
  induction h with
  | part ht hw => exact within_sound S a hw (ha _ ht)
  | right hr => exact hr a
  | both _ _ hg hh => unfold Holds at *; simp only [eval, evals, S.both]; exact ⟨hg, hh⟩

/-- `stated`: each thing asked for is had. -/
theorem meaning_sound (S : Sem U) {M : Meaning} {s : Nat → Term} (hm : Means S M)
    (hs : ∀ c, Closed (s c)) (facts ps : List Term)
    (hr : ∀ r ∈ M.asks, Had S (ps ++ facts) (put s r))
    (a : Asg U) (ha : ∀ t ∈ facts, Holds S a t) : Holds S a (on ps (put s M.says)) := by
  rw [holds_on]
  intro hps
  have := hm (at_ S a s) fun r h => by
    have := had_sound S a (hr r h) fun t ht =>
      (List.mem_append.1 ht).elim (hps t) (ha t)
    unfold Holds at this ⊢
    rwa [eval_image S a hs] at this
  unfold Holds at this ⊢
  rwa [eval_image S a hs]

/-- `evident`: a fact that is right in itself, under any conditions. -/
theorem evident_sound (S : Sem U) (a : Asg U) (ps : List Term) {z : Term} (h : Had S [] z) :
    Holds S a (on ps z) := by
  rw [holds_on]; intro _; exact had_sound S a h (by simp)

/-- `idle`: a fact that says nothing. -/
theorem idle_sound (S : Sem U) (a : Asg U) (ps : List Term) :
    Holds S a (on ps (.app .tru [])) := by
  rw [holds_on]; intro _; simp [Holds, eval, evals, S.tru]

/-! ### What a function means inside a formula -/

/-- What f says at some values of a quantifier's variables is what its
arguments are there: f binds none. -/
def Point (S : Sem U) (f : Op) : Prop :=
  ∀ gs hs e e', gs.map (· e) = hs.map (· e') → S.op f gs e = S.op f hs e'

/-- What f says depends on a variable only where one of its arguments does: a
quantifier has the variable it binds among them. -/
def Local (S : Sem U) : Prop :=
  ∀ f gs v, (∀ g ∈ gs, ∀ e x, g (e.at v x) = g e) → ∀ e x, S.op f gs (e.at v x) = S.op f gs e

/-- f is a quantifier: what it says is what its body is at each value of its
variable, whatever that is called. -/
def Binds (S : Sem U) (f : Op) : Prop :=
  ∀ (i j : Nat) (g h : Env U → U) (e e' : Env U), (∀ x, g (e.at i x) = h (e'.at j x)) →
    S.op f [fun e => e i, g] e = S.op f [fun e => e j, h] e'

mutual
/-- The variable v is not in the term: what `reach` says of it in Nested.pia
is no more than v's own place. -/
def Skips (v : Nat) : Term → Prop
  | .con _ => True
  | .var w => w ≠ v
  | .app _ ts => Skipss v ts
def Skipss (v : Nat) : List Term → Prop
  | [] => True
  | t :: ts => Skips v t ∧ Skipss v ts
end

/-- The variables that a clause reads are bound in it, or in `vs`. -/
inductive Scoped (S : Sem U) : List Nat → Term → Prop where
  | con {vs c} : Scoped S vs (.con c)
  | var {vs v} : v ∈ vs → Scoped S vs (.var v)
  | point {vs f ts} : Point S f → (∀ t ∈ ts, Scoped S vs t) → Scoped S vs (.app f ts)
  | bind {vs f v t} : Binds S f → Scoped S (v :: vs) t → Scoped S vs (.app f [.var v, t])

mutual
/-- The clause with `s c` put for each constant c and the variable `r v` for
each variable v. -/
def rename (s : Nat → Term) (r : Nat → Nat) : Term → Term
  | .con c => s c
  | .var v => .var (r v)
  | .app f ts => .app f (renames s r ts)
def renames (s : Nat → Term) (r : Nat → Nat) : List Term → List Term
  | [] => []
  | t :: ts => rename s r t :: renames s r ts
end

/-- `all_replaced`: two variables of the clause have two names, and no term put
for a constant reads one of them. -/
structure Apart (s : Nat → Term) (r : Nat → Nat) : Prop where
  two : ∀ v w, r v = r w → v = w
  none : ∀ c v, Skips (r v) (s c)

section
omit [Inhabited U]
mutual
theorem eval_skips (S : Sem U) (hl : Local S) (a : Asg U) (v : Nat) :
    ∀ t, Skips v t → ∀ e x, eval S a t (e.at v x) = eval S a t e
  | .con _, _, _, _ => by simp [eval]
  | .var w, h, e, x => by simp only [Skips] at h; simp [eval, Env.at, h]
  | .app f ts, h, e, x => by
      simp only [eval]
      exact hl f _ v (evals_skips S hl a v ts (by simpa [Skips] using h)) e x
theorem evals_skips (S : Sem U) (hl : Local S) (a : Asg U) (v : Nat) :
    ∀ ts, Skipss v ts → ∀ g ∈ evals S a ts, ∀ e x, g (e.at v x) = g e
  | [], _, g, hg => by simp [evals] at hg
  | t :: ts, h, g, hg => by
      simp only [Skipss] at h
      simp only [evals, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact eval_skips S hl a v t h.1
      · exact evals_skips S hl a v ts h.2 g hg
end

/-- Any terms may be put for the constants of a clause, ones that read the
variable of a quantifier around it too, if the clause's own variables are
apart from them: it says of their values what it says. `b` are those. -/
theorem eval_rename (S : Sem U) (hl : Local S) (a b : Asg U) {s : Nat → Term} {r : Nat → Nat}
    (hr : Apart s r) {vs : List Nat} {t : Term} (h : Scoped S vs t) :
    ∀ e e', (∀ c, eval S a (s c) e = b c) → (∀ v ∈ vs, e (r v) = e' v) →
      eval S a (rename s r t) e = eval S b t e' := by
  induction h with
  | con => intro e e' hc _; simpa [rename, eval] using hc _
  | var hv => intro e e' _ he; simpa [rename, eval] using he _ hv
  | @point vs f ts hf _ ih =>
      intro e e' hc he
      simp only [rename, eval]
      refine hf _ _ _ _ ?_
      have : ∀ us : List Term, (∀ t ∈ us, t ∈ ts) →
          (evals S a (renames s r us)).map (· e) = (evals S b us).map (· e') := by
        intro us
        induction us with
        | nil => intro _; simp [renames, evals]
        | cons t us ihu =>
            intro hu
            simp only [renames, evals, List.map_cons]
            rw [ih t (hu t (by simp)) e e' hc he, ihu fun u h => hu u (by simp [h])]
      exact this ts fun _ => id
  | @bind vs f v t hf _ ih =>
      intro e e' hc he
      simp only [rename, renames, eval, evals]
      refine hf (r v) v _ _ e e' fun x => ih _ _ ?_ ?_
      · intro c; rw [eval_skips S hl a (r v) (s c) (hr.none c v)]; exact hc c
      · intro w hw
        by_cases h : w = v
        · simp [Env.at, h]
        · have : r w ≠ r v := fun e => h (hr.two _ _ e)
          simp only [Env.at, h, this, ite_false]
          exact he w ((List.mem_cons.1 hw).resolve_left h)

theorem within_at (S : Sem U) (a : Asg U) (e : Env U) {t z : Term} (h : Within t z) :
    S.yes (eval S a t e) → S.yes (eval S a z e) := by
  induction h with
  | here => exact id
  | left _ ih => intro ht; apply ih; simp only [eval, evals, S.both] at ht; exact ht.1
  | right _ ih => intro ht; apply ih; simp only [eval, evals, S.both] at ht; exact ht.2

end

/-- `d` selects from u, each at any place, give what is as p says. -/
def Deep (S : Sem U) (sel : Op) (p : U → Prop) (e : Env U) : Nat → U → Prop
  | 0, u => p u
  | d + 1, u => ∀ g h, g e = u → Deep S sel p e d (S.op sel [g, h] e)

/-- `of_kind` in Nested.pia: each number d deep in t is as p says, such as no
more than 255. t is a name of the goals, and `Kind` says so of it, by the type
of what it stands for; a literal, which is right of itself; an element of an
array that is so one deeper; an array with one element put in, or the same one
at each place; or one of two that an `if` has. -/
inductive OfKind (S : Sem U) (sel sto all ite : Op) (Kind : Nat → Nat → (U → Prop) → Prop) (p : U → Prop) :
    Nat → Term → Prop where
  | name {d k} : Kind d k p → OfKind S sel sto all ite Kind p d (.con k)
  | value {t} : (∀ a e, p (eval S a t e)) → OfKind S sel sto all ite Kind p 0 t
  | pick {d c x y} : OfKind S sel sto all ite Kind p d x → OfKind S sel sto all ite Kind p d y →
      OfKind S sel sto all ite Kind p d (.app ite [c, x, y])
  | part {d x i} : OfKind S sel sto all ite Kind p (d + 1) x → OfKind S sel sto all ite Kind p d (.app sel [x, i])
  | put {d x i v} : OfKind S sel sto all ite Kind p (d + 1) x → OfKind S sel sto all ite Kind p d v →
      OfKind S sel sto all ite Kind p (d + 1) (.app sto [x, i, v])
  | same {d v} : OfKind S sel sto all ite Kind p d v → OfKind S sel sto all ite Kind p (d + 1) (.app all [v])

/-- What `kinds_right` in Contents.pia makes so: a name stands for a number, or
for what a buffer has in it in some state, and what is in it, d deep, is as the
buffer's type says. -/
def Holding (S : Sem U) (sel : Op) (Kind : Nat → Nat → (U → Prop) → Prop) (a : Asg U) : Prop :=
  ∀ d k p, Kind d k p → ∀ e, Deep S sel p e d (a k)

/-- `in_kind`: what a row asks of such a number is so, whatever variables it
reads. This is the `typed` of `Owed`. An element of an array with one put in is
that one or the array's (`stored`), and of one that has the same at each place
that one (`spread`). -/
theorem kind_sound (S : Sem U) {sel sto all ite : Op} {Kind : Nat → Nat → (U → Prop) → Prop} {p : U → Prop}
    (choose : ∀ c g h e, S.op ite [c, g, h] e = g e ∨ S.op ite [c, g, h] e = h e)
    (stored : ∀ x i v g h e, g e = S.op sto [x, i, v] e → S.op sel [g, h] e = v e ∨ S.op sel [g, h] e = S.op sel [x, h] e)
    (spread : ∀ v g h e, g e = S.op all [v] e → S.op sel [g, h] e = v e)
    {t z : Term} (hk : OfKind S sel sto all ite Kind p 0 t)
    (asks : ∀ a e, p (eval S a t e) → S.yes (eval S a z e)) :
    ∀ a e, Holding S sel Kind a → S.yes (eval S a z e) := by
  intro a e ha
  have any : ∀ d t, OfKind S sel sto all ite Kind p d t → Deep S sel p e d (eval S a t e) := by
    intro d t hk
    induction hk with
    | name hn => simpa only [eval] using ha _ _ _ hn e
    | value hv => exact hv a e
    | @pick d c x y _ _ hx hy =>
        simp only [eval, evals]
        rcases choose (eval S a c) (eval S a x) (eval S a y) e with he | he
        · rw [he]; exact hx
        · rw [he]; exact hy
    | part _ hx => simp only [eval, evals]; exact hx _ _ rfl
    | @put d x i v _ _ hx hv =>
        intro g h hg
        simp only [eval, evals] at hg
        rcases stored _ _ _ g h e hg with he | he
        · rw [he]; exact hv
        · rw [he]; exact hx _ _ rfl
    | same _ hv =>
        intro g h hg
        simp only [eval, evals] at hg
        rw [spread _ g h e hg]; exact hv
  exact asks a e (any _ _ hk)

/-- What `kinds_right` makes so of the other names: each stands for a number, or
the length of a buffer, that is as its type says. -/
def Naming (Kind : Nat → (U → Prop) → Prop) (a : Asg U) : Prop :=
  ∀ k p, Kind k p → p (a k)

/-- `of_number` in Nested.pia: what a row asks of such a name is so. This too is
a `typed` of `Owed`, whose `Typed` is both this and `Holding`. -/
theorem number_sound (S : Sem U) {Kind : Nat → (U → Prop) → Prop} {p : U → Prop} {k : Nat} {z : Term}
    (hk : Kind k p) (asks : ∀ a e, p (eval S a (.con k) e) → S.yes (eval S a z e)) :
    ∀ a e, Naming Kind a → S.yes (eval S a z e) :=
  fun a e ha => asks a e (by simpa only [eval] using ha _ _ hk)

theorem deep_wider (S : Sem U) {sel : Op} {p q : U → Prop} (e : Env U) (h : ∀ x, p x → q x) :
    ∀ d u, Deep S sel p e d u → Deep S sel q e d u
  | 0, _, hu => h _ hu
  | d + 1, _, hu => fun g i hg => deep_wider S e h d _ (hu g i hg)

/-- `ends` in Spans.pia: each number d deep in t is in the range that is worked
out for it, such as 0 to 100. That of a name is by its type, as in `OfKind`, of one
of two both of theirs are in, and of an operator what it gives of any numbers in the
ranges of its operands (`Gives`), or for a less b, which is a and the negation
of b joined, `Takes`. -/
inductive Spanned (S : Sem U) (sel sto all ite plus minus : Op) {R : Type} (In : R → U → Prop)
    (Kind : Nat → Nat → (U → Prop) → Prop) (Gives : Op → R → R → R → Prop) (Takes : R → R → R → Prop) :
    Nat → Term → R → Prop where
  | name {d k r} : Kind d k (In r) → Spanned S sel sto all ite plus minus In Kind Gives Takes d (.con k) r
  | value {t r} : (∀ a e, In r (eval S a t e)) → Spanned S sel sto all ite plus minus In Kind Gives Takes 0 t r
  | wider {d t r q} : Spanned S sel sto all ite plus minus In Kind Gives Takes d t r → (∀ x, In r x → In q x) →
      Spanned S sel sto all ite plus minus In Kind Gives Takes d t q
  | pick {d c x y r} : Spanned S sel sto all ite plus minus In Kind Gives Takes d x r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes d y r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes d (.app ite [c, x, y]) r
  | part {d x i r} : Spanned S sel sto all ite plus minus In Kind Gives Takes (d + 1) x r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes d (.app sel [x, i]) r
  | put {d x i v r} : Spanned S sel sto all ite plus minus In Kind Gives Takes (d + 1) x r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes d v r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes (d + 1) (.app sto [x, i, v]) r
  | same {d v r} : Spanned S sel sto all ite plus minus In Kind Gives Takes d v r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes (d + 1) (.app all [v]) r
  | two {f x y i j r} : Spanned S sel sto all ite plus minus In Kind Gives Takes 0 x i →
      Spanned S sel sto all ite plus minus In Kind Gives Takes 0 y j → Gives f i j r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes 0 (.app f [x, y]) r
  | less {x y i j r} : Spanned S sel sto all ite plus minus In Kind Gives Takes 0 x i →
      Spanned S sel sto all ite plus minus In Kind Gives Takes 0 y j → Takes i j r →
      Spanned S sel sto all ite plus minus In Kind Gives Takes 0 (.app plus [x, .app minus [y]]) r

/-- `spanned` in Spans.pia: what a row asks of such a number is so, if it is so of
each in the range, whatever variables the number reads and on any path. This too
is a `typed` of `Owed`. What the operators give is in Spans.lean. -/
theorem spans_sound (S : Sem U) {sel sto all ite plus minus : Op} {R : Type} {In : R → U → Prop}
    {Kind : Nat → Nat → (U → Prop) → Prop} {Gives : Op → R → R → R → Prop} {Takes : R → R → R → Prop}
    (choose : ∀ c g h e, S.op ite [c, g, h] e = g e ∨ S.op ite [c, g, h] e = h e)
    (stored : ∀ x i v g h e, g e = S.op sto [x, i, v] e → S.op sel [g, h] e = v e ∨ S.op sel [g, h] e = S.op sel [x, h] e)
    (spread : ∀ v g h e, g e = S.op all [v] e → S.op sel [g, h] e = v e)
    (gives : ∀ f g h i j r e, Gives f i j r → In i (g e) → In j (h e) → In r (S.op f [g, h] e))
    (takes : ∀ g h i j r e, Takes i j r → In i (g e) → In j (h e) → In r (S.op plus [g, S.op minus [h]] e))
    {t z : Term} {r : R} (hk : Spanned S sel sto all ite plus minus In Kind Gives Takes 0 t r)
    (asks : ∀ a e, In r (eval S a t e) → S.yes (eval S a z e)) :
    ∀ a e, Holding S sel Kind a → S.yes (eval S a z e) := by
  intro a e ha
  have any : ∀ d t r, Spanned S sel sto all ite plus minus In Kind Gives Takes d t r → Deep S sel (In r) e d (eval S a t e) := by
    intro d t r hk
    induction hk with
    | name hn => simpa only [eval] using ha _ _ _ hn e
    | value hv => exact hv a e
    | wider _ hq hx => exact deep_wider S e hq _ _ hx
    | @pick d c x y r _ _ hx hy =>
        simp only [eval, evals]
        rcases choose (eval S a c) (eval S a x) (eval S a y) e with he | he
        · rw [he]; exact hx
        · rw [he]; exact hy
    | part _ hx => simp only [eval, evals]; exact hx _ _ rfl
    | @put d x i v r _ _ hx hv =>
        intro g h hg
        simp only [eval, evals] at hg
        rcases stored _ _ _ g h e hg with he | he
        · rw [he]; exact hv
        · rw [he]; exact hx _ _ rfl
    | same _ hv =>
        intro g h hg
        simp only [eval, evals] at hg
        rw [spread _ g h e hg]; exact hv
    | two _ _ hg hx hy => simp only [eval, evals]; exact gives _ _ _ _ _ _ e hg hx hy
    | less _ _ hg hx hy => simp only [eval, evals]; exact takes _ _ _ _ _ e hg hx hy
  exact asks a e (any _ _ _ hk)

/-- `fits_in` in Fitted.pia: a name may be taken to have the range of the type that
the code makes of the loop's variable. `own` are the names of one loop, k that
of its variable and h that of whether a round is run. In each round k is in the
range, which is what the goal claims that it fits. That goal assumes no fact that
rests on this, by `later`. Whatever the other names are, those of the loop can be
what they are in a round, or no round is run, h says so, and k is any number in
the range. Either way k is in it. -/
theorem fitted_sound {U : Type} {p : U → Prop} {own : Nat → Prop} {Round : Asg U → Prop} {k h : Nat} (no u : U)
    (hk : own k) (hh : own h) (apart : k ≠ h) (fits : ∀ b, Round b → p (b k)) (some : p u) (a : Asg U) :
    ∃ b : Asg U, (∀ n, ¬ own n → b n = a n) ∧ p (b k) ∧ (Round b ∨ b h = no) := by
  by_cases hr : ∃ b : Asg U, (∀ n, ¬ own n → b n = a n) ∧ Round b
  · obtain ⟨b, hb, hround⟩ := hr
    exact ⟨b, hb, fits b hround, Or.inl hround⟩
  · refine ⟨fun n => if n = k then u else if n = h then no else a n, ?_, ?_, Or.inr ?_⟩
    · intro n hn
      have h1 : n ≠ k := fun e => hn (e ▸ hk)
      have h2 : n ≠ h := fun e => hn (e ▸ hh)
      simp [h1, h2]
    · simpa using some
    · simp [Ne.symm apart]

/-- It needs the range to have a number in it (`has_any`): where a loop runs no
round each goal in it is so, one that says that the variable fits in a type of no
number too. -/
theorem fitted_needed :
    ∃ (p : Nat → Prop) (Round : Asg Nat → Prop), (∀ b, Round b → p (b 0)) ∧ ¬ ∃ b : Asg Nat, p (b 0) :=
  ⟨fun _ => False, fun _ => False, fun _ hb => hb, fun ⟨_, hb⟩ => hb⟩

/-- `owed`: z is a part of a condition, or of a fact before where it reads no
variable, or a bound that those facts and the conditions `qs`, which read no
variable either, give a number (`sized_sound`), or right
whatever its constants and variables are, or wherever the
arrays have in them what their types say (`Typed`), or joins two. -/
inductive Owed (S : Sem U) (Typed : Asg U → Prop) (facts ps : List Term) : Term → Prop where
  | path {p z} : p ∈ ps → Within p z → Owed S Typed facts ps z
  | fact {t z} : t ∈ facts → Within t z → Closed z → Owed S Typed facts ps z
  | right {z} : (∀ a e, S.yes (eval S a z e)) → Owed S Typed facts ps z
  | sized {z} {qs : List Term} : Closed z → (∀ q ∈ qs, q ∈ ps ∧ Closed q) →
      (∀ a, (∀ t ∈ facts, Holds S a t) → (∀ q ∈ qs, Holds S a q) → Holds S a z) → Owed S Typed facts ps z
  | typed {z} : (∀ a e, Typed a → S.yes (eval S a z e)) → Owed S Typed facts ps z
  | both {g h} : Owed S Typed facts ps g → Owed S Typed facts ps h → Owed S Typed facts ps (.app .both [g, h])

theorem owed_sound (S : Sem U) {Typed : Asg U → Prop} (a : Asg U) (ht : Typed a) (e : Env U) {facts ps : List Term} {z : Term}
    (h : Owed S Typed facts ps z) (hf : ∀ t ∈ facts, Holds S a t)
    (hp : ∀ p ∈ ps, S.yes (eval S a p e)) : S.yes (eval S a z e) := by
  induction h with
  | path hm hw => exact within_at S a e hw (hp _ hm)
  | fact hm hw hc => rw [eval_closed S a _ hc e (fun _ => default)]; exact within_sound S a hw (hf _ hm)
  | right hr => exact hr a e
  | sized hc hq hr =>
      rw [eval_closed S a _ hc e (fun _ => default)]
      refine hr a hf fun q h => ?_
      have := hp q (hq q h).1
      rwa [eval_closed S a _ (hq q h).2 e (fun _ => default)] at this
  | typed hr => exact hr a e ht
  | both _ _ hg hh => simp only [eval, evals, S.both]; exact ⟨hg, hh⟩

/-- `sure`: what is made of such clauses. `Rows` are the meanings the file
states, `every` the quantifier and `same` equality. What the types say
(`in_types`) needs no row. Under a quantifier only
those conditions outside are kept that do not read its variable: `past_var`. -/
inductive Built (S : Sem U) (Typed : Asg U → Prop) (Rows : Meaning → Prop) (every same : Op) (facts : List Term) :
    List Term → Term → Prop where
  | tru {ps} : Built S Typed Rows every same facts ps (.app .tru [])
  | same {ps g} : Built S Typed Rows every same facts ps (.app same [g, g])
  | path {ps p z} : p ∈ ps → Within p z → Built S Typed Rows every same facts ps z
  | typed {ps z} : (∀ a e, Typed a → S.yes (eval S a z e)) → Built S Typed Rows every same facts ps z
  | told {ps M s r} : Rows M → Apart s r → Scoped S [] M.says →
      (∀ q ∈ M.asks, Scoped S [] q ∧ Owed S Typed facts ps (rename s r q)) →
      Built S Typed Rows every same facts ps (rename s r M.says)
  | both {ps g h} : Built S Typed Rows every same facts ps g → Built S Typed Rows every same facts ps h →
      Built S Typed Rows every same facts ps (.app .both [g, h])
  | under {ps p t} : Built S Typed Rows every same facts (p :: ps) t →
      Built S Typed Rows every same facts ps (.app .imp [p, t])
  | all {ps qs v t} : (∀ q ∈ qs, q ∈ ps ∧ Skips v q) → Built S Typed Rows every same facts qs t →
      Built S Typed Rows every same facts ps (.app every [.var v, t])

theorem built_sound (S : Sem U) {Typed : Asg U → Prop} {Rows : Meaning → Prop} {every same : Op}
    (hm : ∀ M, Rows M → Means S M)
    (hl : Local S)
    (hall : ∀ v g e, (∀ x, S.yes (g (e.at v x))) → S.yes (S.op every [fun e => e v, g] e))
    (hsame : ∀ g e, S.yes (S.op same [g, g] e))
    (a : Asg U) (ht : Typed a) {facts : List Term} (hf : ∀ t ∈ facts, Holds S a t) {ps : List Term} {t : Term}
    (h : Built S Typed Rows every same facts ps t) :
    ∀ e, (∀ p ∈ ps, S.yes (eval S a p e)) → S.yes (eval S a t e) := by
  induction h with
  | tru => intro e _; simp only [eval, evals]; exact S.tru e
  | same => intro e _; simp only [eval, evals]; exact hsame _ e
  | path hp hw => intro e h; exact within_at S a e hw (h _ hp)
  | typed hr => intro e _; exact hr a e ht
  | told hM hap hs hr =>
      intro e h
      rw [eval_rename S hl a _ hap hs e (fun _ => default) (fun _ => rfl) (by simp)]
      refine hm _ hM _ fun q hq => ?_
      have := owed_sound S a ht e (hr q hq).2 hf h
      rwa [eval_rename S hl a _ hap (hr q hq).1 e (fun _ => default) (fun _ => rfl) (by simp)] at this
  | both _ _ hg hh => intro e h; simp only [eval, evals, S.both]; exact ⟨hg e h, hh e h⟩
  | under _ ih =>
      intro e h; simp only [eval, evals, S.imp]
      exact fun hp => ih e (by simpa using ⟨hp, h⟩)
  | all hq _ ih =>
      intro e h; simp only [eval, evals]
      refine hall _ _ _ fun x => ih _ fun q hm => ?_
      rw [eval_skips S hl a _ q (hq q hm).2]; exact h q (hq q hm).1

/-- `nested`: a fact that is so, under no condition, holds. -/
theorem nested_sound (S : Sem U) {Typed : Asg U → Prop} {Rows : Meaning → Prop} {every same : Op}
    (hm : ∀ M, Rows M → Means S M)
    (hl : Local S)
    (hall : ∀ v g e, (∀ x, S.yes (g (e.at v x))) → S.yes (S.op every [fun e => e v, g] e))
    (hsame : ∀ g e, S.yes (S.op same [g, g] e))
    (a : Asg U) (ht : Typed a) {facts : List Term} (hf : ∀ t ∈ facts, Holds S a t) {t : Term}
    (h : Built S Typed Rows every same facts [] t) : Holds S a t :=
  built_sound S hm hl hall hsame a ht hf h _ (by simp)

/-! ### What a goal proved -/

/-- Names given values, the last first: each by a term that reads no name (`N`),
and none twice. `unread` in Steps.pia asks this of each before it. -/
inductive Names (N : Nat → Prop) : List (Nat × Term) → Prop where
  | nil : Names N []
  | cons {k e ds} : Names N ds → N k → Free N e → (∀ d ∈ ds, d.1 ≠ k) → Names N ((k, e) :: ds)

theorem names_free {N : Nat → Prop} {ds : List (Nat × Term)} (h : Names N ds) :
    ∀ d ∈ ds, Free N d.2 := by
  induction h with
  | nil => simp
  | cons _ _ he _ ih =>
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact he
      · exact ih d hd

theorem names_met (S : Sem U) {N : Nat → Prop} (a : Asg U) {ds : List (Nat × Term)}
    (h : Names N ds) : ∃ b : Asg U, (∀ c, ¬ N c → b c = a c) ∧
      ∀ d ∈ ds, b d.1 = eval S b d.2 (fun _ => default) := by
  classical
  induction h with
  | nil => exact ⟨a, fun _ _ => rfl, by simp⟩
  | @cons k e ds hds hk he hne ih =>
      obtain ⟨b, hb, hd⟩ := ih
      let b' : Asg U := fun c => if c = k then eval S b e (fun _ => default) else b c
      have hbb : ∀ c, ¬ N c → b' c = b c := fun c hc => by
        have : c ≠ k := fun h => hc (h ▸ hk)
        simp [b', this]
      have hfree := names_free (.cons hds hk he hne)
      refine ⟨b', fun c hc => (hbb c hc).trans (hb c hc), ?_⟩
      intro d hd'
      rw [eval_free S hbb d.2 (hfree d hd')]
      rcases List.mem_cons.1 hd' with rfl | hd'
      · simp [b']
      · simp only [b', hne d hd', ite_false]; exact hd d hd'

/-- What a goal assumes, the last fact first: each is one that holds (`first`),
or is `plain`: whatever the names' values are (`P`), it holds where those
before it do. -/
inductive Sure (S : Sem U) (P : Asg U → Prop) (first : Term → Prop) : List Term → Prop where
  | nil : Sure S P first []
  | first {t ts} : Sure S P first ts → first t → Sure S P first (t :: ts)
  | plain {t ts} : Sure S P first ts → (∀ a, P a → (∀ z ∈ ts, Holds S a z) → Holds S a t) →
      Sure S P first (t :: ts)

theorem sure_sound (S : Sem U) {P : Asg U → Prop} {first : Term → Prop} {ts : List Term}
    (h : Sure S P first ts) (a : Asg U) (hp : P a) (hf : ∀ t, first t → Holds S a t) :
    ∀ t ∈ ts, Holds S a t := by
  induction h with
  | nil => simp
  | first _ ht ih =>
      intro t hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hf _ ht
      · exact ih t hm
  | plain _ ht ih =>
      intro t hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ht a hp ih
      · exact ih t hm

/-- `repeated`: a goal was proved from facts that hold and read no name, from
names, and from `plain` facts among them. A plain fact holds of any values, as
a definition does, or of any that agree with these but on the names, as what
the function's own contract asks for does, or follows from those before it, as
what a buffer's elements are does. What the goal claims reads no name, so it
holds whatever values the names have. -/
theorem repeat_sound (S : Sem U) {N : Nat → Prop} {facts known : List Term}
    {ds : List (Nat × Term)} {q : Term} (hds : Names N ds)
    (hf : ∀ t ∈ facts, Free N t) (hq : Free N q) (a : Asg U) (ha : ∀ t ∈ facts, Holds S a t)
    (hk : Sure S (fun b => ∀ c, ¬ N c → b c = a c)
      (fun t => t ∈ facts ∨ ∃ d ∈ ds, ∀ b, b d.1 = eval S b d.2 (fun _ => default) → Holds S b t) known)
    (hg : ∀ b, (∀ t ∈ known, Holds S b t) → Holds S b q) : Holds S a q := by
  obtain ⟨b, hb, hd⟩ := names_met S a hds
  have same : ∀ t, Free N t → (Holds S b t ↔ Holds S a t) := fun t ht => by
    unfold Holds; rw [eval_free S hb t ht]
  refine (same q hq).1 (hg b (sure_sound S hk b hb fun t ht => ?_))
  rcases ht with ht | ⟨d, hm, h⟩
  · exact (same t (hf t ht)).2 (ha t ht)
  · exact h b (hd d hm)

/-! ### What a function's goals start from -/

/-- `entry_ok`: a goal of a function was proved from facts that its contract
asks for (`asks`: the preconditions, and what the parameters' types say), over
the contract's own constants. At a call whose terms `s` meet each of those, on
whatever path, the claim holds with the call's terms in it. -/
theorem entry_sound (S : Sem U) {asks facts : List Term} {q : Term} {s : Nat → Term}
    (hs : ∀ c, Closed (s c)) (hf : ∀ t ∈ facts, t ∈ asks)
    (hg : ∀ a, (∀ t ∈ facts, Holds S a t) → Holds S a q)
    (b : Asg U) (hb : ∀ t ∈ asks, Holds S b (put s t)) : Holds S b (put s q) := by
  have image : ∀ t, Holds S b (put s t) ↔ Holds S (at_ S b s) t := by
    intro t; unfold Holds; rw [eval_image S b hs]
  exact (image q).2 (hg _ fun t ht => (image t).1 (hb t (hf t ht)))

/-- `renamed`: a term of the contract, and the same but for names: where the
contract has a term, the function may have what a fact that is known says is
that term, or one that is it but for names. Where the contract picks a term on
a condition that is known, the function may have that term alone. Nothing under an operator that is not `plain`, such as a
quantifier, may differ. -/
inductive Renamed (eq pick : Op) (plain : Op → Prop) (known : List Term) : Term → Term → Prop where
  | same (t) : Renamed eq pick plain known t t
  | name {t z q} : .app eq [q, z] ∈ known → Renamed eq pick plain known t z → Renamed eq pick plain known t q
  | choice {c t e q} : c ∈ known → Renamed eq pick plain known t q → Renamed eq pick plain known (.app pick [c, t, e]) q
  | one {f t q} : plain f → Renamed eq pick plain known t q →
      Renamed eq pick plain known (.app f [t]) (.app f [q])
  | two {f t q t' q'} : plain f → Renamed eq pick plain known t q → Renamed eq pick plain known t' q' →
      Renamed eq pick plain known (.app f [t, t']) (.app f [q, q'])
  | three {f t q t' q' t'' q''} : plain f → Renamed eq pick plain known t q →
      Renamed eq pick plain known t' q' → Renamed eq pick plain known t'' q'' →
      Renamed eq pick plain known (.app f [t, t', t'']) (.app f [q, q', q''])

/-- Such terms have the same value. A plain operator reads its arguments
where it is read itself, and the equality is equality. -/
theorem renamed_eval (S : Sem U) {eq pick : Op} {plain : Op → Prop}
    (same : ∀ g h e, S.yes (S.op eq [g, h] e) → g e = h e)
    (choose : ∀ c g h e, S.yes (c e) → S.op pick [c, g, h] e = g e)
    (here : ∀ f, plain f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    (a : Asg U) {known : List Term} (hk : ∀ t ∈ known, Holds S a t) {t q : Term}
    (h : Renamed eq pick plain known t q) :
    eval S a t (fun _ => default) = eval S a q (fun _ => default) := by
  induction h with
  | same => rfl
  | name hm _ ih =>
    have := hk _ hm
    unfold Holds at this
    simp only [eval, evals] at this
    exact ih.trans (same _ _ _ this).symm
  | choice hm _ ih =>
    have := hk _ hm
    unfold Holds at this
    simp only [eval, evals]
    exact (choose _ _ _ _ this).trans ih
  | one hf _ ih =>
    simp only [eval, evals]
    exact here _ hf _ _ _ (by simp [ih])
  | two hf _ _ ih ih' =>
    simp only [eval, evals]
    exact here _ hf _ _ _ (by simp [ih, ih'])
  | three hf _ _ _ ih ih' ih'' =>
    simp only [eval, evals]
    exact here _ hf _ _ _ (by simp [ih, ih', ih''])

/-- `says` in Entry.pia: what a contract asks for holds with the names that a
function's facts give to parts of it. -/
theorem renamed_sound (S : Sem U) {eq pick : Op} {plain : Op → Prop}
    (same : ∀ g h e, S.yes (S.op eq [g, h] e) → g e = h e)
    (choose : ∀ c g h e, S.yes (c e) → S.op pick [c, g, h] e = g e)
    (here : ∀ f, plain f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    (a : Asg U) {known : List Term} (hk : ∀ t ∈ known, Holds S a t) {t q : Term}
    (h : Renamed eq pick plain known t q) (ht : Holds S a t) : Holds S a q := by
  unfold Holds at *
  rwa [← renamed_eval S same choose here a hk h]

/-- `borne` (tools/pia-check/Promises.pia): with the function's terms `s` for
the contract's constants, a clause of the contract is, but for names, the claim
of a goal of the function that was proved. -/
def Borne (S : Sem U) (eq pick : Op) (plain : Op → Prop) (facts : Asg U → Prop) (s : Nat → Term)
    (q : Term) : Prop :=
  ∃ known z, (∀ a, facts a → ∀ t ∈ known, Holds S a t) ∧ Renamed eq pick plain known (put s q) z ∧
    ∀ a, facts a → (∀ t ∈ known, Holds S a t) → Holds S a z

/-- `follows` in Promises.pia: the contract's term, with the function's terms for
its constants, is the one a goal claims but for conditions that `always` says are
so whatever the quantifiers' variables are, such as that an element of a buffer
is in its type's range. `up` has the operators whose second argument may be
weaker: `implies`, `or` and a quantifier. -/
inductive Follows (up : Op → Prop) (always : Term → Prop) : Term → Term → Prop
  | same (t) : Follows up always t t
  | second {f r p q} : up f → Follows up always p q → Follows up always (.app f [r, p]) (.app f [r, q])
  | both {p q p' q'} : Follows up always p q → Follows up always p' q' →
      Follows up always (.app .both [p, p']) (.app .both [q, q'])
  | typed {c p q} : always c → Follows up always p q → Follows up always p (.app .imp [c, q])

theorem follows_eval (S : Sem U) {up : Op → Prop} {always : Term → Prop}
    (weaker : ∀ f, up f → ∀ r g h e, (∀ e', S.yes (g e') → S.yes (h e')) → S.yes (S.op f [r, g] e) → S.yes (S.op f [r, h] e))
    (a : Asg U) (ha : ∀ c, always c → ∀ e, S.yes (eval S a c e)) {p q : Term} (h : Follows up always p q) :
    ∀ e, S.yes (eval S a q e) → S.yes (eval S a p e) := by
  induction h with
  | same => exact fun _ h => h
  | second hf _ ih =>
    intro e
    simp only [eval, evals]
    exact weaker _ hf _ _ _ e ih
  | both _ _ ih ih' =>
    intro e
    simp only [eval, evals, S.both]
    exact fun h => ⟨ih e h.1, ih' e h.2⟩
  | typed hc _ ih =>
    intro e h
    simp only [eval, evals, S.imp] at h
    exact ih e (h (ha _ hc e))

/-- So such a clause is one that the goal bears out. -/
theorem follows_sound (S : Sem U) {up : Op → Prop} {always : Term → Prop} {eq pick : Op} {plain : Op → Prop}
    {facts : Asg U → Prop} {s : Nat → Term} {known : List Term} {q z : Term}
    (weaker : ∀ f, up f → ∀ r g h e, (∀ e', S.yes (g e') → S.yes (h e')) → S.yes (S.op f [r, g] e) → S.yes (S.op f [r, h] e))
    (hk : ∀ a, facts a → ∀ t ∈ known, Holds S a t)
    (ha : ∀ a, facts a → ∀ c, always c → ∀ e, S.yes (eval S a c e))
    (h : Follows up always (put s q) z) (hz : ∀ a, (∀ t ∈ known, Holds S a t) → Holds S a z) :
    Borne S eq pick plain facts s q :=
  ⟨known, put s q, hk, .same _, fun a hf hka => follows_eval S weaker a (ha a hf) h _ (hz a hka)⟩

/-- `echoed` in Promises.pia: `names` says of terms of the function that each is what
a function that it passes its parameters on to gives for them. Where equal arguments give equal results that is what
the name means (`named_back` in Raised.lean), so it holds of each run, and the
contract may have the name where the goal has the term. -/
theorem echoed_sound (S : Sem U) {eq pick : Op} {plain : Op → Prop} {facts : Asg U → Prop} {s : Nat → Term}
    {known names : List Term} {q z : Term} (hk : ∀ a, facts a → ∀ t ∈ known, Holds S a t)
    (hn : ∀ a, facts a → ∀ t ∈ names, Holds S a t) (h : Renamed eq pick plain (known ++ names) (put s q) z)
    (hz : ∀ a, (∀ t ∈ known, Holds S a t) → Holds S a z) : Borne S eq pick plain facts s q :=
  ⟨known ++ names, z, fun a hf t ht => (List.mem_append.1 ht).elim (hk a hf t) (hn a hf t), h,
    fun a _ hka => hz a fun t ht => hka t (List.mem_append.2 (.inl ht))⟩

/-- `clamped` in Promises.pia: a contract may have an element of a buffer only
where that is in the range of its type, and something else where not. Each is in
it, which `hc` says, so the goal may have the element itself. -/
theorem clamped_sound (S : Sem U) {eq pick ite : Op} {plain : Op → Prop} {facts : Asg U → Prop} {s : Nat → Term}
    {known names : List Term} {q z : Term} (hk : ∀ a, facts a → ∀ t ∈ known, Holds S a t)
    (alike : ∀ g h e, g e = h e → S.yes (S.op eq [g, h] e))
    (chosen : ∀ c g h e, S.yes (c e) → S.op ite [c, g, h] e = g e)
    (hc : ∀ t ∈ names, ∃ c x o, t = .app eq [.app ite [c, x, o], x] ∧ ∀ a, facts a → ∀ e, S.yes (eval S a c e))
    (h : Renamed eq pick plain (known ++ names) (put s q) z)
    (hz : ∀ a, (∀ t ∈ known, Holds S a t) → Holds S a z) : Borne S eq pick plain facts s q := by
  refine echoed_sound S hk (fun a hf t ht => ?_) h hz
  obtain ⟨c, x, o, rfl, hc⟩ := hc t ht
  simp only [Holds, eval, evals]
  exact alike _ _ _ (chosen _ _ _ _ (hc a hf _))

/-- `given_back` in Returns.pia, of an `ensures`: a clause that says no more than
what the function's code gives (`given_back` in Raised.lean) needs no goal. -/
theorem code_sound (S : Sem U) {eq pick : Op} {plain : Op → Prop} {facts : Asg U → Prop} {s : Nat → Term}
    {q : Term} (h : ∀ a, facts a → Holds S a (put s q)) : Borne S eq pick plain facts s q :=
  ⟨[], put s q, fun _ _ t ht => (by simp at ht), .same _, fun a hf _ => h a hf⟩

/-- What the calls of a function assume is what the function proves (`Meets`
is what `promise_sound` starts from). `runs` says that the function has a run
from every arguments that meet its preconditions, over whose values the facts
of its goals hold; `s` has the constants of the parameters for themselves, and
for what a call makes the term that the function gives back. `rest` is what
piac says of a call's results in itself, as their types, which this rule does
not look at. -/
theorem borne_sound (S : Sem U) {K : Contract} {eq pick : Op} {plain : Op → Prop}
    {facts : Asg U → Prop} {s : Nat → Term}
    (same : ∀ g h e, S.yes (S.op eq [g, h] e) → g e = h e)
    (choose : ∀ c g h e, S.yes (c e) → S.op pick [c, g, h] e = g e)
    (here : ∀ f, plain f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    (closed : ∀ c, Closed (s c)) (own : ∀ c, ¬ K.made c → s c = .con c)
    (runs : ∀ a : Asg U, (∀ r ∈ K.pre, Holds S a r) → ∃ b : Asg U, (∀ c, ¬ K.made c → b c = a c) ∧ facts b ∧
      ∀ q ∈ K.always, Holds S b (put s q))
    (rest : ∀ a : Asg U, ∃ b : Asg U, (∀ c, ¬ K.made c → b c = a c) ∧ ∀ q ∈ K.always, Holds S b q)
    (apart : ∀ r ∈ K.pre, Free K.made r)
    (hb : ∀ q ∈ K.post, Borne S eq pick plain facts s q) : Meets S K := by
  intro a
  by_cases hp : ∀ r ∈ K.pre, Holds S a r
  · obtain ⟨b, hold, hf, ha⟩ := runs a hp
    have image : ∀ t, Holds S b (put s t) ↔ Holds S (at_ S b s) t := by
      intro t; unfold Holds; rw [eval_image S b closed]
    refine ⟨at_ S b s, ?_, fun q hq => (image q).1 (ha q hq), fun _ q hq => ?_⟩
    · intro c hc
      simp only [at_, own c hc, eval]
      exact hold c hc
    · obtain ⟨known, z, hk, hr, hz⟩ := hb q hq
      refine (image q).1 ?_
      have := hz b hf (hk b hf)
      unfold Holds at *
      rwa [renamed_eval S same choose here b (hk b hf) hr]
  · obtain ⟨b, hold, ha⟩ := rest a
    refine ⟨b, hold, ha, fun h => absurd (fun r hr => ?_) hp⟩
    have := h r hr
    unfold Holds at *
    rwa [eval_free S (fun c hc => (hold c hc).symm) r (apart r hr)]

/-- `all_given` (tools/pia-check/Given.pia) and `agrees` (Promises.pia): what a
run of the function called proves of itself, the clause q with its terms `s` for
the contract's constants, holds with the caller's terms `u` for them, over the
caller's own run. A value v of the contract is a parameter, a result or a
parameter as the call leaves it, and `val v` what it is in the one run that both
see. `says v c` is that the core file has the constant c for v. The function has
each value it says of a constant be what its term is, and the caller has some
such value for each constant that q reads. -/
theorem given_sound (S : Sem U) {V : Type} {says : V → Nat → Prop} {val : V → U}
    {reads : Nat → Prop} {s u : Nat → Term} (hs : ∀ c, Closed (s c)) (hu : ∀ c, Closed (u c))
    (a b : Asg U)
    (agrees : ∀ v c, reads c → says v c → eval S b (s c) (fun _ => default) = val v)
    (given : ∀ c, reads c → ∃ v, says v c ∧ eval S a (u c) (fun _ => default) = val v)
    {q : Term} (free : Free (fun c => ¬ reads c) q) (h : Holds S b (put s q)) :
    Holds S a (put u q) := by
  have hc : ∀ c, ¬ ¬ reads c → at_ S b s c = at_ S a u c := by
    intro c hc
    have hr := Classical.not_not.1 hc
    obtain ⟨v, hv, he⟩ := given c hr
    exact (agrees v c hr hv).trans he.symm
  unfold Holds at *
  rw [eval_image S a hu, ← eval_free S hc q free, ← eval_image S b hs]
  exact h

/-- `given` (tools/pia-check/Given.pia): the same where the function called has
what its term for a constant is be only one of the values that the core file says
it is, as the rules of Returns.pia and Restated.pia do, and the caller has it be
each of them. -/
theorem given_each (S : Sem U) {V : Type} {says : V → Nat → Prop} {val : V → U}
    {reads : Nat → Prop} {s u : Nat → Term} (hs : ∀ c, Closed (s c)) (hu : ∀ c, Closed (u c))
    (a b : Asg U)
    (one : ∀ c, reads c → ∃ v, says v c ∧ eval S b (s c) (fun _ => default) = val v)
    (each : ∀ v c, reads c → says v c → eval S a (u c) (fun _ => default) = val v)
    {q : Term} (free : Free (fun c => ¬ reads c) q) (h : Holds S b (put s q)) :
    Holds S a (put u q) := by
  have hc : ∀ c, ¬ ¬ reads c → at_ S b s c = at_ S a u c := by
    intro c hc
    have hr := Classical.not_not.1 hc
    obtain ⟨v, hv, he⟩ := one c hr
    exact he.trans (each v c hr hv).symm
  unfold Holds at *
  rw [eval_image S a hu, ← eval_free S hc q free, ← eval_image S b hs]
  exact h

/-- `given_back` (tools/pia-check/Given.pia): the caller may leave out a value v
that the constant is said to be, where the function called has one value for v and
for another, u, that the caller has it be. -/
theorem given_same (S : Sem U) {V : Type} {says : V → Nat → Prop} {val : V → U}
    {u : Nat → Term} (a : Asg U) {reads : Nat → Prop}
    (each : ∀ v c, reads c → says v c → eval S a (u c) (fun _ => default) = val v ∨
      ∃ w, says w c ∧ eval S a (u c) (fun _ => default) = val w ∧ val v = val w) :
    ∀ v c, reads c → says v c → eval S a (u c) (fun _ => default) = val v := by
  intro v c hr hv
  rcases each v c hr hv with h | ⟨w, _, h, same⟩
  · exact h
  · exact h.trans same.symm

/-- One value on each side is not enough: a constant said to be both 0 and 1 is 0
for the function called and 1 for the caller. -/
theorem each_needed : ∃ (says : Bool → Nat → Prop) (val : Bool → Nat) (s u : Nat → Nat),
    (∃ v, says v 0 ∧ s 0 = val v) ∧ (∃ v, says v 0 ∧ u 0 = val v) ∧ s 0 ≠ u 0 :=
  ⟨fun _ _ => True, fun v => if v then 1 else 0, fun _ => 0, fun _ => 1,
    ⟨false, trivial, rfl⟩, ⟨true, trivial, rfl⟩, by decide⟩

/-- `cell`: a clause that holds whatever the constant k is, as what a buffer's
type says of its elements does of any index, holds with a closed term for k,
and each other constant as it is. -/
theorem cell_sound (S : Sem U) {q i : Term} {k : Nat} (hi : Closed i) (a : Asg U)
    (h : ∀ u : U, Holds S (fun c => if c = k then u else a c) q) :
    Holds S a (put (fun c => if c = k then i else .con c) q) := by
  have hs : ∀ c, Closed ((fun c => if c = k then i else .con c) c) := by
    intro c; by_cases hc : c = k <;> simp [hc, hi, Closed]
  have := h (eval S a i (fun _ => default))
  unfold Holds at this ⊢
  rw [eval_image S a hs]
  have e : at_ S a (fun c => if c = k then i else .con c) =
      fun c => if c = k then eval S a i (fun _ => default) else a c := by
    funext c; by_cases hc : c = k <;> simp [at_, hc, eval]
  rwa [e]

/-- `wider`: a number between two is between any two that are no closer: the
first is the clause's own or is known to be no greater, and the second its own
or known to be no less. -/
theorem wider_sound (S : Sem U) {le : Op}
    (trans : ∀ g h k e, S.yes (S.op le [g, h] e) → S.yes (S.op le [h, k] e) → S.yes (S.op le [g, k] e))
    (a : Asg U) {x x' y y' : Term} (h : Holds S a (.app le [x', y']))
    (hx : x = x' ∨ Holds S a (.app le [x, x'])) (hy : y' = y ∨ Holds S a (.app le [y', y])) :
    Holds S a (.app le [x, y]) := by
  unfold Holds at *
  simp only [eval, evals] at *
  have hl : S.yes (S.op le [eval S a x, eval S a y'] fun _ => default) := by
    rcases hx with rfl | hx
    · exact h
    · exact trans _ _ _ _ hx h
  rcases hy with rfl | hy
  · exact hl
  · exact trans _ _ _ _ hl hy

/-! ### What a theory says -/

/-- `lawful`: a term with no constant holds of any if it holds of some. -/
theorem law_sound (S : Sem U) {t : Term} (ht : Free (fun _ => True) t) {a : Asg U}
    (h : Holds S a t) (b : Asg U) : Holds S b t := by
  unfold Holds at *
  rwa [← eval_free S (a := a) (b := b) (fun _ hc => absurd trivial hc) t ht]

/-! ### What a loop's goals prove -/

/-- A loop: the constants that stand for what it changes, and the terms for the
values these start with and the ones an iteration leaves. In Loops.pia they are
the constants of one phase, `first` and `next`. -/
structure Loop where
  changes : Nat → Prop
  first : Nat → Term
  next : Nat → Term

/-- The terms are closed, and any other constant stays as it is. -/
structure Loop.Fits (L : Loop) : Prop where
  first : ∀ c, Closed (L.first c)
  next : ∀ c, Closed (L.next c)
  first_old : ∀ c, ¬ L.changes c → L.first c = .con c
  next_old : ∀ c, ¬ L.changes c → L.next c = .con c

/-- An iteration that starts from b: it gives the constants `body` holds of new
values, and meets `runs`, what its other facts and its path say. -/
def Goes (body : Nat → Prop) (runs : Asg U → Prop) (b m : Asg U) : Prop :=
  (∀ c, ¬ body c → m c = b c) ∧ runs m

/-- The values at the start of each iteration, from the values a before. -/
inductive Reached (S : Sem U) (L : Loop) (body : Nat → Prop) (runs : Asg U → Prop) (a : Asg U) :
    Asg U → Prop where
  | start : Reached S L body runs a (at_ S a L.first)
  | round {b m} : Reached S L body runs a b → Goes body runs b m →
      Reached S L body runs a (at_ S m L.next)

/-- An invariant: the fact is that `says` holds on the path `path`, and the goal
on entry asked for it on `enters`. -/
structure Inv where
  path : Term
  says : Term
  enters : Term

def Inv.fact (x : Inv) : Term := on [x.path] x.says

/-- `holds_round`, but for the goal after an iteration: the path of the fact
goes on from the one of the goal on entry, and that goal reads no constant that
the loop or its body gives a value. -/
structure Enters (S : Sem U) (L : Loop) (body : Nat → Prop) (before : List Term) (x : Inv) : Prop where
  leads : ∀ a, Holds S a x.path → Holds S a x.enters
  path : Free (fun c => L.changes c ∨ body c) x.enters
  says : Free body (put L.first x.says)
  goal : ∀ a, (∀ t ∈ before, Holds S a t) → Holds S a (on [x.enters] (put L.first x.says))

mutual
theorem free_put {L : Loop} {body : Nat → Prop} (h : ∀ c, ¬ L.changes c → L.first c = .con c) :
    ∀ t, Free body (put L.first t) → Free (fun c => body c ∧ ¬ L.changes c) t
  | .con c, ht => by
      simp only [Free]
      rintro ⟨hb, hc⟩
      simp only [put, h c hc, Free] at ht
      exact ht hb
  | .var _, _ => by simp [Free]
  | .app _ ts, ht => by
      simp only [Free, put] at ht ⊢
      exact frees_put h ts ht
theorem frees_put {L : Loop} {body : Nat → Prop} (h : ∀ c, ¬ L.changes c → L.first c = .con c) :
    ∀ ts, Frees body (puts L.first ts) → Frees (fun c => body c ∧ ¬ L.changes c) ts
  | [], _ => by simp [Frees]
  | t :: ts, ht => by
      simp only [Frees, puts] at ht ⊢
      exact ⟨free_put h t ht.1, frees_put h ts ht.2⟩
end

theorem holds_image (S : Sem U) (a : Asg U) {s : Nat → Term} (h : ∀ c, Closed (s c)) (t : Term) :
    Holds S a (put s t) ↔ Holds S (at_ S a s) t := by
  unfold Holds; rw [eval_image S a h]

theorem holds_free (S : Sem U) {N : Nat → Prop} {a b : Asg U} (h : ∀ c, ¬ N c → a c = b c)
    {t : Term} (ht : Free N t) : Holds S a t ↔ Holds S b t := by
  unfold Holds; rw [eval_free S h t ht]

/-- What the loop and its body give no value is as it was before the loop. -/
theorem reached_old (S : Sem U) {L : Loop} (hL : L.Fits) {body : Nat → Prop}
    {runs : Asg U → Prop} {a b : Asg U} (h : Reached S L body runs a b) :
    ∀ c, ¬ (L.changes c ∨ body c) → b c = a c := by
  induction h with
  | start => intro c hc; simp [at_, hL.first_old c (fun h => hc (.inl h)), eval]
  | round _ hm ih =>
      intro c hc
      simp only [at_, hL.next_old c (fun h => hc (.inl h)), eval]
      exact (hm.1 c (fun h => hc (.inr h))).trans (ih c hc)

/-- A goal on entry gives what it claims of the first values, on its path. -/
theorem enters_sound (S : Sem U) {L : Loop} (hL : L.Fits) {body : Nat → Prop} {before : List Term}
    {x : Inv} (hx : Enters S L body before x) {a : Asg U} (ha : ∀ t ∈ before, Holds S a t)
    (he : Holds S a x.enters) : Holds S (at_ S a L.first) x.says :=
  (holds_image S a hL.first _).1 ((holds_on S a _ _).1 (hx.goal a ha) (by simpa using he))

/-- `loop_ok`: in each iteration m the facts before the loop hold, and so does
each invariant. The goals after an iteration may assume all of them. -/
theorem loop_sound (S : Sem U) {L : Loop} (hL : L.Fits) {body : Nat → Prop}
    (apart : ∀ c, body c → ¬ L.changes c) {runs : Asg U → Prop} {before : List Term} {xs : List Inv}
    (hb : ∀ t ∈ before, Free (fun c => L.changes c ∨ body c) t)
    (hx : ∀ x ∈ xs, Enters S L body before x)
    (hn : ∀ x ∈ xs, ∀ m, (∀ t ∈ before, Holds S m t) → (∀ y ∈ xs, Holds S m y.fact) → runs m →
      Holds S m (put L.next x.says))
    (a : Asg U) (ha : ∀ t ∈ before, Holds S a t) {b m : Asg U} (h : Reached S L body runs a b)
    (hm : Goes body runs b m) :
    (∀ t ∈ before, Holds S m t) ∧ ∀ x ∈ xs, Holds S m x.fact := by
  have step : ∀ {b m}, Reached S L body runs a b → Goes body runs b m →
      (∀ x ∈ xs, Holds S a x.enters → Holds S b x.says) →
      (∀ t ∈ before, Holds S m t) ∧ ∀ x ∈ xs, Holds S m x.fact := by
    intro b m h hm ih
    have old : ∀ c, ¬ (L.changes c ∨ body c) → m c = a c := fun c hc =>
      (hm.1 c (fun h => hc (.inr h))).trans (reached_old S hL h c hc)
    refine ⟨fun t ht => (holds_free S old (hb t ht)).2 (ha t ht), fun x h => ?_⟩
    rw [Inv.fact, holds_on]
    intro hp
    have he := (holds_free S old (hx x h).path).1 ((hx x h).leads _ (hp _ (by simp)))
    refine (holds_free S (fun c hc => hm.1 c fun h => hc ⟨h, apart c h⟩)
      (free_put hL.first_old _ (hx x h).says)).2 (ih x h he)
  refine step h hm ?_
  clear hm
  induction h with
  | start => intro x h he; exact enters_sound S hL (hx x h) ha he
  | round hr hm ih =>
      intro x h _
      obtain ⟨hf, hxs⟩ := step hr hm ih
      exact (holds_image S _ hL.next _).1 (hn x h _ hf hxs hm.2)

/-- The values after the loop, for which K has names of its own: the first
ones, or those that an iteration left. -/
inductive Left (S : Sem U) (L K : Loop) (body : Nat → Prop) (runs : Asg U → Prop) (a : Asg U) :
    Asg U → Prop where
  | none : Left S L K body runs a (at_ S a K.first)
  | after {b m} : Reached S L body runs a b → Goes body runs b m →
      Left S L K body runs a (at_ S m K.next)

/-- The invariant after the loop, by the same goals. -/
theorem leave_sound (S : Sem U) {L K : Loop} (hL : L.Fits) (hK : K.Fits) {body body' : Nat → Prop}
    (apart : ∀ c, body c → ¬ L.changes c) {runs : Asg U → Prop} {before : List Term} {xs : List Inv}
    (hb : ∀ t ∈ before, Free (fun c => L.changes c ∨ body c) t)
    (hx : ∀ x ∈ xs, Enters S L body before x)
    (hn : ∀ x ∈ xs, ∀ m, (∀ t ∈ before, Holds S m t) → (∀ y ∈ xs, Holds S m y.fact) → runs m →
      Holds S m (put L.next x.says))
    {z : Inv} (hz : Enters S K body' before z)
    (hl : ∀ m, (∀ t ∈ before, Holds S m t) → (∀ y ∈ xs, Holds S m y.fact) → runs m →
      Holds S m (put K.next z.says))
    (a : Asg U) (ha : ∀ t ∈ before, Holds S a t) {b : Asg U} (h : Left S L K body runs a b) :
    Holds S b z.fact := by
  rw [Inv.fact, holds_on]
  intro hp
  have he := hz.leads _ (hp _ (by simp))
  cases h with
  | none =>
      refine enters_sound S hK hz ha ((holds_free S (fun c hc => ?_) hz.path).1 he)
      simp [at_, hK.first_old c (fun h => hc (.inl h)), eval]
  | after hr hm =>
      obtain ⟨hf, hxs⟩ := loop_sound S hL apart hb hx hn a ha hr hm
      exact (holds_image S _ hK.next _).1 (hl _ hf hxs hm.2)

/-- `needless` (tools/pia-check/Elements.pia): a proved goal asks for `q` where
the conditions `cs` are so, one within the other, and what the goal assumes
gives each, such as that an element is in its type's range. So it holds
without them. -/
theorem needless_sound (S : Sem U) {facts cs : List Term} {p q : Term}
    (hq : ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a (on (p :: cs) q))
    (hc : ∀ c ∈ cs, ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a c) :
    ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a (on [p] q) := by
  intro a ha
  rw [holds_on]
  intro hp
  refine (holds_on S a q (p :: cs)).1 (hq a ha) fun c h => ?_
  rcases List.mem_cons.1 h with rfl | h
  · exact hp c (by simp)
  · exact hc c h a ha

/-- `under` (tools/pia-check/Calls.pia): so it does for each value of the
quantified variables. -/
theorem under_sound (S : Sem U) (a : Asg U) (q : Term) (e : Env U) :
    ∀ cs, S.yes (eval S a (on cs q) e) → (∀ c ∈ cs, S.yes (eval S a c e)) → S.yes (eval S a q e)
  | [], h, _ => h
  | c :: cs, h, hc => by
      simp only [on, eval, evals, S.imp] at h
      exact under_sound S a q e cs (h (hc c (by simp))) fun d hd => hc d (by simp [hd])

/-- `eased` (tools/pia-check/Calls.pia) and `opened` (tools/pia-check/Loops.pia):
so it does in a quantifier's body, when each of the conditions holds for every
value of the variables. `filled_sound` gives that of the elements of a buffer
that reads no variable, whatever index they are read at. `every` is the
quantifier, whose claim follows from a stronger one. -/
theorem eased_sound (S : Sem U) {every : Op}
    (weaker : ∀ v g h e, (∀ e', S.yes (g e') → S.yes (h e')) → S.yes (S.op every [v, g] e) → S.yes (S.op every [v, h] e))
    {facts cs : List Term} {p v r q : Term}
    (hq : ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a (on [p] (.app every [v, .app .imp [r, on cs q]])))
    (hc : ∀ c ∈ cs, ∀ a, (∀ f ∈ facts, Holds S a f) → ∀ e, S.yes (eval S a c e)) :
    ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a (on [p] (.app every [v, .app .imp [r, q]])) := by
  intro a ha
  rw [holds_on]
  intro hp
  refine weaker _ _ _ _ (fun e' h => ?_) ((holds_on S a _ [p]).1 (hq a ha) hp)
  simp only [eval, evals, S.imp] at h ⊢
  exact fun hr => under_sound S a q e' cs (h hr) fun c hc' => hc c hc' a ha e'

/-- `weaker` (tools/pia-check/Loops.pia): where `t` holds, so does `u`. Each of
what `u` joins is one of what `t` joins, or is that under a condition `q` that
asks for more: each of what `t`'s own condition joins is a part of `q`, as a
goal on a path says the path too. -/
inductive Gives : Term → Term → Prop where
  | tru {q} : Gives q (.app .tru [])
  | among {q p} : Within q p → Gives q p
  | both {q g h} : Gives q g → Gives q h → Gives q (.app .both [g, h])

inductive Weaker : Term → Term → Prop where
  | same {t} : Weaker t t
  | under {p q z} : Gives q p → Weaker (.app .imp [p, z]) (.app .imp [q, z])
  | both {t t' u u'} : Weaker t u → Weaker t' u' → Weaker (.app .both [t, t']) (.app .both [u, u'])

theorem gives_sound (S : Sem U) (a : Asg U) (e : Env U) {q p : Term} (h : Gives q p) :
    S.yes (eval S a q e) → S.yes (eval S a p e) := by
  induction h with
  | tru => intro _; simp only [eval, evals]; exact S.tru e
  | among hw => exact within_at S a e hw
  | both _ _ ih ih' => intro hq; simp only [eval, evals, S.both]; exact ⟨ih hq, ih' hq⟩

theorem weaker_sound (S : Sem U) (a : Asg U) (e : Env U) {t u : Term} (h : Weaker t u) :
    S.yes (eval S a t e) → S.yes (eval S a u e) := by
  induction h with
  | same => exact id
  | under hg =>
      intro ht
      simp only [eval, evals, S.imp] at ht ⊢
      exact fun hq => ht (gives_sound S a e hg hq)
  | both _ _ ih ih' =>
      intro ht
      simp only [eval, evals, S.both] at ht ⊢
      exact ⟨ih ht.1, ih' ht.2⟩

/-- `opened`: a goal that asks for `q` of each value of a variable where `u` is
so proves it where `t` is, of which `u` follows. -/
theorem opened_sound (S : Sem U) {every : Op}
    (less : ∀ v g h e, (∀ e', S.yes (g e') → S.yes (h e')) → S.yes (S.op every [v, g] e) → S.yes (S.op every [v, h] e))
    {facts : List Term} {p v t u q : Term} (hw : Weaker t u)
    (hq : ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a (on [p] (.app every [v, .app .imp [u, q]]))) :
    ∀ a, (∀ f ∈ facts, Holds S a f) → Holds S a (on [p] (.app every [v, .app .imp [t, q]])) := by
  intro a ha
  rw [holds_on]
  intro hp
  refine less _ _ _ _ (fun e' h => ?_) ((holds_on S a _ [p]).1 (hq a ha) hp)
  simp only [eval, evals, S.imp] at h ⊢
  exact fun ht => h (weaker_sound S a e' hw ht)

/-- `told`: the loop's goals say it of a term `says` with what a call's facts
say a constant is in the place of the constant (`known`, each on a path that
the invariant's goes on from), so `loop_sound` gives the invariant with that
term in it. Then it holds with the constant, which the loop does not change. -/
theorem told_sound (S : Sem U) {eq pick : Op} {plain : Op → Prop}
    (same : ∀ g h e, S.yes (S.op eq [g, h] e) → g e = h e)
    (choose : ∀ c g h e, S.yes (c e) → S.op pick [c, g, h] e = g e)
    (here : ∀ f, plain f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    {x : Inv} {known : List Term} {q : Term} (h : Renamed eq pick plain known x.says q)
    {m : Asg U} (hx : Holds S m x.fact)
    (hk : ∀ t ∈ known, ∃ p, (Holds S m x.path → Holds S m p) ∧ Holds S m (on [p] t)) :
    Holds S m (on [x.path] q) := by
  rw [holds_on]
  intro hp
  have hp := hp x.path (by simp)
  refine renamed_sound S same choose here m (fun t ht => ?_) h ((holds_on S m _ _).1 hx (by simpa using hp))
  obtain ⟨p, hpp, hf⟩ := hk t ht
  exact (holds_on S m _ _).1 hf (by simpa using hpp hp)

/-- `looser` (tools/pia-check/Loops.pia): so it does where the goals say more
than that, `p`, under conditions that `always` says are so whatever the
quantifiers' variables are, wherever `Follows` has them. `slack`
(tools/pia-check/Elements.pia) is such a condition: it only says that elements
of buffers are in the ranges of their types. `loosened` (tools/pia-check/Calls.pia)
is the same of a fact that says what a goal asked for, by `follows_eval`. -/
theorem looser_sound (S : Sem U) {up : Op → Prop} {always : Term → Prop} {eq pick : Op} {plain : Op → Prop}
    (weaker : ∀ f, up f → ∀ r g h e, (∀ e', S.yes (g e') → S.yes (h e')) → S.yes (S.op f [r, g] e) → S.yes (S.op f [r, h] e))
    (same : ∀ g h e, S.yes (S.op eq [g, h] e) → g e = h e)
    (choose : ∀ c g h e, S.yes (c e) → S.op pick [c, g, h] e = g e)
    (here : ∀ f, plain f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    {x : Inv} {known : List Term} {p q : Term} (h : Renamed eq pick plain known p q) (hf : Follows up always p x.says)
    {m : Asg U} (hm : ∀ c, always c → ∀ e, S.yes (eval S m c e)) (hx : Holds S m x.fact)
    (hk : ∀ t ∈ known, ∃ p, (Holds S m x.path → Holds S m p) ∧ Holds S m (on [p] t)) :
    Holds S m (on [x.path] q) := by
  refine told_sound S same choose here (x := { x with says := p }) h ?_ hk
  refine (holds_on S m p _).2 fun hp => ?_
  exact follows_eval S weaker m hm hf _ ((holds_on S m x.says _).1 hx hp)

/-- `guarded` (tools/pia-check/Loops.pia): t is u but that a side of a
comparison, one of `cmp`, may be what a choice of u is where a condition holds
that the goal's facts say does: piac asks in a goal whether a shift is in range,
and not in the invariant, where the rest of the invariant says that it is. -/
inductive Eased (pick : Op) (sure : Term → Prop) : Term → Term → Prop
  | same (t) : Eased pick sure t t
  | out {d t z} : sure d → Eased pick sure t (.app pick [d, t, z])
  | less {d c t z} : sure d → Eased pick sure (.app pick [c, t, z]) (.app pick [.app .both [d, c], t, z])

inductive Guarded (cmp : Op → Prop) (pick : Op) (sure : Term → Prop) : Term → Term → Prop
  | same (t) : Guarded cmp pick sure t t
  | both {p q p' q'} : Guarded cmp pick sure p p' → Guarded cmp pick sure q q' →
      Guarded cmp pick sure (.app .both [p, q]) (.app .both [p', q'])
  | sides {f p q p' q'} : cmp f → Eased pick sure p p' → Eased pick sure q q' →
      Guarded cmp pick sure (.app f [p, q]) (.app f [p', q'])

/-- So a goal that claims u of what an iteration leaves, t, gives t of it, which is
what `loop_sound` asks for. -/
theorem guarded_sound (S : Sem U) {cmp : Op → Prop} {pick : Op} {sure : Term → Prop}
    (yes : ∀ c x y e, S.yes (c e) → S.op pick [c, x, y] e = x e)
    (cond : ∀ c d x y e, (S.yes (c e) ↔ S.yes (d e)) → S.op pick [c, x, y] e = S.op pick [d, x, y] e)
    (here : ∀ f, cmp f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    {m : Asg U} (hs : ∀ d, sure d → ∀ e, S.yes (eval S m d e)) {t u : Term} (h : Guarded cmp pick sure t u) :
    Holds S m u → Holds S m t := by
  have side : ∀ {t u}, Eased pick sure t u → ∀ e, eval S m t e = eval S m u e := by
    intro t u h e
    cases h with
    | same => rfl
    | out hd => simp only [eval, evals]; exact (yes _ _ _ e (hs _ hd e)).symm
    | less hd =>
        simp only [eval, evals]
        exact cond _ _ _ _ e ⟨fun h => (S.both _ _ e).2 ⟨hs _ hd e, h⟩, fun h => ((S.both _ _ e).1 h).2⟩
  induction h with
  | same => exact id
  | both _ _ ih ih' =>
      simp only [Holds, eval, evals, S.both]
      exact fun h => ⟨ih h.1, ih' h.2⟩
  | @sides f p q p' q' hf hp hq =>
      simp only [Holds, eval, evals]
      rw [here f hf [eval S m p, eval S m q] [eval S m p', eval S m q'] _ (by simp [side hp, side hq])]
      exact id

/-! ### What is at most what -/

/-- `on_way`: what the conditions `so`, which hold, and `no`, which do not,
say between them. -/
inductive OnWay (so no : List Term) : Term → Prop where
  | tru : OnWay so no (.app .tru [])
  | so {q z} : q ∈ so → Within q z → OnWay so no z
  | no {q} : q ∈ no → OnWay so no (.app .neg [q])
  | both {y z} : OnWay so no y → OnWay so no z → OnWay so no (.app .both [y, z])

/-- `bounds`: the fact says that u is at most v, or so of a wider range. `Up`
is `up_to`: the same term, or two literals in order. -/
inductive Bounds (le : Op) (Up : Term → Term → Prop) (so no : List Term) (u v : Term) : Term → Prop where
  | says {p q} : Up u p → Up q v → Bounds le Up so no u v (.app le [p, q])
  | left {y z} : Bounds le Up so no u v y → Bounds le Up so no u v (.app .both [y, z])
  | right {y z} : Bounds le Up so no u v z → Bounds le Up so no u v (.app .both [y, z])
  | on {p z} : OnWay so no p → Bounds le Up so no u v z → Bounds le Up so no u v (.app .imp [p, z])

/-- `at_most`: by the facts, u is at most v where the conditions `so` hold and
`no` do not. -/
inductive AtMost (le ite : Op) (Up : Term → Term → Prop) (facts : List Term) :
    List Term → List Term → Term → Term → Prop where
  | up {so no u v} : Up u v → AtMost le ite Up facts so no u v
  | fact {so no u v t} : t ∈ facts → Bounds le Up so no u v t → AtMost le ite Up facts so no u v
  | low {so no c x y v} : AtMost le ite Up facts (c :: so) no x v → AtMost le ite Up facts so (c :: no) y v →
      AtMost le ite Up facts so no (.app ite [c, x, y]) v
  | high {so no c x y u} : AtMost le ite Up facts (c :: so) no u x → AtMost le ite Up facts so (c :: no) u y →
      AtMost le ite Up facts so no u (.app ite [c, x, y])

theorem on_way_sound (S : Sem U) (a : Asg U) {so no : List Term} (hs : ∀ q ∈ so, Holds S a q)
    (hn : ∀ q ∈ no, ¬ Holds S a q) {z : Term} (h : OnWay so no z) : Holds S a z := by
  induction h with
  | tru => simp [Holds, eval, evals, S.tru]
  | so hq hw => exact within_sound S a hw (hs _ hq)
  | no hq => have := hn _ hq; unfold Holds at *; simpa only [eval, evals, S.neg] using this
  | both _ _ iy iz => unfold Holds at *; simp only [eval, evals, S.both]; exact ⟨iy, iz⟩

/-- Ranges.pia: a range that a loop keeps a value in (`stays_in` in Loops.pia)
follows from what a goal may assume, so it holds of what the loop starts with
and of what an iteration leaves, as `loop_sound` and `leave_sound` ask of an
invariant. -/
theorem at_most_sound (S : Sem U) {le ite : Op} {Up : Term → Term → Prop}
    (trans : ∀ g h k e, S.yes (S.op le [g, h] e) → S.yes (S.op le [h, k] e) → S.yes (S.op le [g, k] e))
    (yes : ∀ c x y e, S.yes (c e) → S.op ite [c, x, y] e = x e)
    (not : ∀ c x y e, ¬ S.yes (c e) → S.op ite [c, x, y] e = y e)
    (cong : ∀ g g' h h' e, g e = g' e → h e = h' e → S.op le [g, h] e = S.op le [g', h'] e)
    (a : Asg U) (hu : ∀ u v, Up u v → Holds S a (.app le [u, v])) {facts : List Term}
    (hf : ∀ t ∈ facts, Holds S a t) {so no : List Term} {u v : Term}
    (h : AtMost le ite Up facts so no u v) :
    (∀ q ∈ so, Holds S a q) → (∀ q ∈ no, ¬ Holds S a q) → Holds S a (.app le [u, v]) := by
  have bound : ∀ {so no u v t}, Bounds le Up so no u v t → (∀ q ∈ so, Holds S a q) →
      (∀ q ∈ no, ¬ Holds S a q) → Holds S a t → Holds S a (.app le [u, v]) := by
    intro so no u v t hb hs hn
    induction hb with
    | says hp hq =>
        intro ht
        exact wider_sound S trans a ht (.inr (hu _ _ hp)) (.inr (hu _ _ hq))
    | left _ ih => intro ht; unfold Holds at ht; simp only [eval, evals, S.both] at ht; exact ih ht.1
    | right _ ih => intro ht; unfold Holds at ht; simp only [eval, evals, S.both] at ht; exact ih ht.2
    | on hp _ ih =>
        intro ht; unfold Holds at ht; simp only [eval, evals, S.imp] at ht
        exact ih (ht (on_way_sound S a hs hn hp))
  have more : ∀ {P : Term → Prop} {c : Term} {qs : List Term}, P c → (∀ q ∈ qs, P q) → ∀ q ∈ c :: qs, P q := by
    intro P c qs hc hq q hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hc
    · exact hq q hm
  induction h with
  | up h => intro _ _; exact hu _ _ h
  | fact ht hb => intro hs hn; exact bound hb hs hn (hf _ ht)
  | @low so no c x y v _ _ ix iy =>
      intro hs hn
      by_cases hc : Holds S a c
      · have := ix (more hc hs) hn
        unfold Holds at *; simp only [eval, evals] at *
        rwa [cong _ (eval S a x) _ (eval S a v) _ (yes _ _ _ _ hc) rfl]
      · have := iy hs (more hc hn)
        unfold Holds at *; simp only [eval, evals] at *
        rwa [cong _ (eval S a y) _ (eval S a v) _ (not _ _ _ _ hc) rfl]
  | @high so no c x y u _ _ ix iy =>
      intro hs hn
      by_cases hc : Holds S a c
      · have := ix (more hc hs) hn
        unfold Holds at *; simp only [eval, evals] at *
        rwa [cong _ (eval S a u) _ (eval S a x) _ rfl (yes _ _ _ _ hc)]
      · have := iy hs (more hc hn)
        unfold Holds at *; simp only [eval, evals] at *
        rwa [cong _ (eval S a u) _ (eval S a y) _ rfl (not _ _ _ _ hc)]

/-- `in_range` (tools/pia-check/Carried.pia): each comparison in the term, with
the values `s` for constants, is one that `At` holds of. -/
inductive InRange (le : Op) (At : Term → Term → Prop) (s : Nat → Term) : Term → Prop where
  | le {u v} : At (put s u) (put s v) → InRange le At s (.app le [u, v])
  | both {x y} : InRange le At s x → InRange le At s y → InRange le At s (.app .both [x, y])

theorem in_range_sound (S : Sem U) {le : Op} {At : Term → Term → Prop} (a : Asg U)
    (ha : ∀ u v, At u v → Holds S a (.app le [u, v])) {s : Nat → Term} {t : Term}
    (h : InRange le At s t) : Holds S a (put s t) := by
  induction h with
  | le h => simpa only [put, puts] using ha _ _ h
  | both _ _ ix iy =>
      unfold Holds at *
      simp only [put, puts, eval, evals, S.both] at *
      exact ⟨ix, iy⟩

/-- The range of a constant, which piac assumes on no path. -/
def range (t : Term) : Inv := ⟨.app .tru [], t, .app .tru []⟩

/-- `carried_ok` (tools/pia-check/Carried.pia): the facts before the loop put
what it starts with in a range, and those at the end of an iteration, on its
path, which `way` has, put what that leaves in it (`At` and `At'`, by
`at_most_sound` or `sized_sound`). So the range is what `loop_sound` and
`leave_sound` ask of an invariant, one of those that the facts at the end of an
iteration may have among them. L has the loop's constants for `loop_sound`, and
those after it for `leave_sound`. -/
theorem carried_sound (S : Sem U) {L : Loop} {body : Nat → Prop} {le : Op}
    {before after way : List Term} {At At' : Term → Term → Prop} {t : Term}
    (new : Free body (put L.first t))
    (ha : ∀ a, (∀ q ∈ before, Holds S a q) → ∀ u v, At u v → Holds S a (.app le [u, v]))
    (ha' : ∀ m, (∀ q ∈ after, Holds S m q) → (∀ q ∈ way, Holds S m q) →
      ∀ u v, At' u v → Holds S m (.app le [u, v]))
    (first : InRange le At L.first t) (next : InRange le At' L.next t) :
    Enters S L body before (range t) ∧
      ∀ m, (∀ q ∈ after, Holds S m q) → (∀ q ∈ way, Holds S m q) →
        Holds S m (put L.next (range t).says) :=
  ⟨⟨fun _ => id, by simp [range, Free, Frees], new,
      fun a h => (holds_on S a _ _).2 fun _ => in_range_sound S a (ha a h) first⟩,
    fun m h hw => in_range_sound S m (ha' m h hw) next⟩

/-- `top_in` and `low_in`: what a fact says, or a part of it, on a path that
this one goes on from. -/
inductive Says (so no : List Term) (z : Term) : Term → Prop where
  | self : Says so no z z
  | left {x y} : Says so no z x → Says so no z (.app .both [x, y])
  | right {x y} : Says so no z y → Says so no z (.app .both [x, y])
  | on {p x} : OnWay so no p → Says so no z x → Says so no z (.app .imp [p, x])

/-- `ends` (tools/pia-check/Ends.pia): u is what the term t of an iteration is
after the loop, where the conditions `so` hold. `to c d` is that the loop
leaves in d what c is for, `still` that it leaves c as it is, and `known` has
what the facts of the iteration say its other constants are, each on a path. -/
inductive Ends (eq ite : Op) (plain : Op → Prop) (to : Nat → Nat → Prop) (still : Nat → Prop)
    (known : List Term) : List Term → Term → Term → Prop where
  | leaves {so c d} : to c d → Ends eq ite plain to still known so (.con c) (.con d)
  | still {so c} : still c → Ends eq ite plain to still known so (.con c) (.con c)
  | said {so p c t u} : on [p] (.app eq [.con c, t]) ∈ known → OnWay so [] p →
      Ends eq ite plain to still known so t u → Ends eq ite plain to still known so (.con c) u
  | same {so f ts us} : plain f → ts.length = us.length →
      (∀ i (h : i < ts.length) (h' : i < us.length), Ends eq ite plain to still known so ts[i] us[i]) →
      Ends eq ite plain to still known so (.app f ts) (.app f us)
  | ite {so c x y c' x' y'} : Ends eq ite plain to still known so c c' →
      Ends eq ite plain to still known (c :: so) x x' → Ends eq ite plain to still known so y y' →
      Ends eq ite plain to still known so (.app ite [c, x, y]) (.app ite [c', x', y'])

omit [Inhabited U] in
theorem evals_map (S : Sem U) (a : Asg U) : ∀ ts, evals S a ts = ts.map (eval S a)
  | [] => rfl
  | t :: ts => by simp [evals, evals_map S a ts]

/-- `end_ok`: the loop ends when its test c is not so of the values m that an
iteration starts with, on its path p. Those are the values after the loop, b,
so there u is not so. -/
theorem end_sound (S : Sem U) {eq ite : Op} {plain : Op → Prop}
    (same : ∀ g h e, S.yes (S.op eq [g, h] e) → g e = h e)
    (here : ∀ f, plain f → ∀ gs hs e, gs.map (· e) = hs.map (· e) → S.op f gs e = S.op f hs e)
    (yes : ∀ c x y e, S.yes (c e) → S.op ite [c, x, y] e = x e)
    (not : ∀ c x y e, ¬ S.yes (c e) → S.op ite [c, x, y] e = y e)
    {to : Nat → Nat → Prop} {still : Nat → Prop} {known : List Term} {m b : Asg U}
    (hto : ∀ c d, to c d → m c = b d) (hs : ∀ c, still c → m c = b c)
    (hk : ∀ t ∈ known, Holds S m t) {path round c u : Term}
    (h : Ends eq ite plain to still known [round] c u)
    (hm : Holds S b path → Holds S m round ∧ ¬ Holds S m c) :
    Holds S b (on [path] (.app .neg [u])) := by
  have key : ∀ {so t u}, Ends eq ite plain to still known so t u → (∀ q ∈ so, Holds S m q) →
      eval S m t (fun _ => default) = eval S b u (fun _ => default) := by
    intro so t u h
    induction h with
    | leaves h => intro _; simpa [eval] using hto _ _ h
    | still h => intro _; simpa [eval] using hs _ h
    | said hd hp _ ih =>
        intro hq
        rw [← ih hq]
        have := (holds_on S m _ _).1 (hk _ hd) (by simpa using on_way_sound S m hq (by simp) hp)
        exact same _ _ _ (by simpa [Holds, eval, evals] using this)
    | same hf hn _ ih =>
        intro hq
        simp only [eval, evals_map]
        refine here _ hf _ _ _ (List.ext_getElem (by simp [hn]) fun i h h' => ?_)
        simpa using ih i (by simpa using h) (by simpa using h') hq
    | @ite so c x y c' x' y' _ _ _ ih ih' ih'' =>
        intro hq
        have hc := ih hq
        simp only [eval, evals]
        by_cases h : S.yes (eval S m c fun _ => default)
        · rw [yes _ _ _ _ h, yes _ _ _ _ (hc ▸ h)]
          exact ih' (by simpa using ⟨h, hq⟩)
        · rw [not _ _ _ _ h, not _ _ _ _ (hc ▸ h)]
          exact ih'' hq
  rw [holds_on]
  intro hp
  obtain ⟨hr, hc⟩ := hm (hp _ (by simp))
  have e := key h (by simpa using hr)
  unfold Holds at hc ⊢
  simp only [eval, evals, S.neg]
  rwa [← e]

/-- `tops`: a fact or a condition that holds says that u is no greater than k,
or one that does not hold says it, such as `u > k`. -/
inductive Tops (Cap Uncap : Term → Term → Nat → Prop) (facts so no : List Term) (u : Term) (k : Nat) : Prop where
  | so {t z} : t ∈ so ++ facts → Says so no z t → Cap z u k → Tops Cap Uncap facts so no u k
  | no {q} : q ∈ no → Uncap q u k → Tops Cap Uncap facts so no u k

/-- `sized`: by the facts and the path, a value is no less than 0 and no
greater than h. `Lit` reads a literal, `Low z u` is that z says that u is no
less than 0, and `Gives f g h k` that f makes of two that are so of g and of h,
where it needs them, one that is so of k (Sizes.lean); `By f g n k` says it of
a second term that is a literal. `Splits f` is that f makes of a value no
greater one where the second term is greater than 0, as `More z y` is that z
says of y. -/
inductive Sized (ite : Op) (Lit : Term → Nat → Prop) (Low : Term → Term → Prop)
    (Cap Uncap : Term → Term → Nat → Prop) (Gives : Op → Option Nat → Option Nat → Nat → Prop)
    (By : Op → Nat → Nat → Nat → Prop) (More : Term → Term → Prop) (Splits : Op → Prop) (facts : List Term) :
    List Term → List Term → Term → Nat → Prop where
  | lit {so no u h} : Lit u h → Sized ite Lit Low Cap Uncap Gives By More Splits facts so no u h
  | told {so no u t z k} : t ∈ so ++ facts → Says so no z t → Low z u → Tops Cap Uncap facts so no u k →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no u k
  | less {so no u h k} : Sized ite Lit Low Cap Uncap Gives By More Splits facts so no u h → Tops Cap Uncap facts so no u k →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no u (min h k)
  | ite {so no c x y h k} : Sized ite Lit Low Cap Uncap Gives By More Splits facts (c :: so) no x h →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so (c :: no) y k →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no (.app ite [c, x, y]) (max h k)
  | two {so no f x y h k m} : Sized ite Lit Low Cap Uncap Gives By More Splits facts so no x h →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no y k → Gives f (some h) (some k) m →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no (.app f [x, y]) m
  | first {so no f x y h m} : Sized ite Lit Low Cap Uncap Gives By More Splits facts so no x h → Gives f (some h) none m →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no (.app f [x, y]) m
  | second {so no f x y k m} : Sized ite Lit Low Cap Uncap Gives By More Splits facts so no y k → Gives f none (some k) m →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no (.app f [x, y]) m
  | by_lit {so no f x y h n m} : Sized ite Lit Low Cap Uncap Gives By More Splits facts so no x h → Lit y n → By f h n m →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no (.app f [x, y]) m
  | split {so no f x y t z h} : Splits f → Sized ite Lit Low Cap Uncap Gives By More Splits facts so no x h →
      t ∈ so ++ facts → Says so no z t → More z y →
      Sized ite Lit Low Cap Uncap Gives By More Splits facts so no (.app f [x, y]) h

/-- Sizes.pia: `Over` is that a value is no less than 0, `Under h` that it is
no greater than h, `Is n` that it is n, and `Past` that it is greater than 0. -/
theorem sized_sound (S : Sem U) {ite : Op} {Lit : Term → Nat → Prop} {Low : Term → Term → Prop}
    {Cap Uncap : Term → Term → Nat → Prop} {Gives : Op → Option Nat → Option Nat → Nat → Prop}
    {By : Op → Nat → Nat → Nat → Prop} {More : Term → Term → Prop} {Splits : Op → Prop} (Over Past : U → Prop) (Under Is : Nat → U → Prop)
    (yes : ∀ c x y e, S.yes (c e) → S.op ite [c, x, y] e = x e)
    (not : ∀ c x y e, ¬ S.yes (c e) → S.op ite [c, x, y] e = y e)
    (a : Asg U)
    (lit : ∀ u h, Lit u h → (Over (eval S a u fun _ => default) ∧ Under h (eval S a u fun _ => default)) ∧
      Is h (eval S a u fun _ => default))
    (low : ∀ z u, Low z u → Holds S a z → Over (eval S a u fun _ => default))
    (cap : ∀ z u k, Cap z u k → Holds S a z → Under k (eval S a u fun _ => default))
    (uncap : ∀ q u k, Uncap q u k → ¬ Holds S a q → Under k (eval S a u fun _ => default))
    (wider : ∀ h k x, Under h x → h ≤ k → Under k x)
    (gives : ∀ f g h i j k e, Gives f i j k → (∀ n ∈ i, Over (g e) ∧ Under n (g e)) →
      (∀ n ∈ j, Over (h e) ∧ Under n (h e)) → Over (S.op f [g, h] e) ∧ Under k (S.op f [g, h] e))
    (byLit : ∀ f g h i n k e, By f i n k → Over (g e) ∧ Under i (g e) → Is n (h e) →
      Over (S.op f [g, h] e) ∧ Under k (S.op f [g, h] e))
    (more : ∀ z u, More z u → Holds S a z → Past (eval S a u fun _ => default))
    (splits : ∀ f g h i e, Splits f → Over (g e) ∧ Under i (g e) → Past (h e) →
      Over (S.op f [g, h] e) ∧ Under i (S.op f [g, h] e))
    {facts : List Term} (hf : ∀ t ∈ facts, Holds S a t) {so no : List Term} {u : Term} {h : Nat}
    (hz : Sized ite Lit Low Cap Uncap Gives By More Splits facts so no u h) :
    (∀ q ∈ so, Holds S a q) → (∀ q ∈ no, ¬ Holds S a q) →
    Over (eval S a u fun _ => default) ∧ Under h (eval S a u fun _ => default) := by
  have also : ∀ {P : Term → Prop} {c : Term} {qs : List Term}, P c → (∀ q ∈ qs, P q) → ∀ q ∈ c :: qs, P q := by
    intro P c qs hc hq q hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hc
    · exact hq q hm
  have said : ∀ {so no z t}, Says so no z t → (∀ q ∈ so, Holds S a q) → (∀ q ∈ no, ¬ Holds S a q) →
      Holds S a t → Holds S a z := by
    intro so no z t h hs hn
    induction h with
    | self => exact id
    | left _ ih => intro ht; unfold Holds at ht; simp only [eval, evals, S.both] at ht; exact ih ht.1
    | right _ ih => intro ht; unfold Holds at ht; simp only [eval, evals, S.both] at ht; exact ih ht.2
    | on hp _ ih =>
        intro ht; unfold Holds at ht; simp only [eval, evals, S.imp] at ht
        exact ih (ht (on_way_sound S a hs hn hp))
  have all : ∀ {so : List Term}, (∀ q ∈ so, Holds S a q) → ∀ t ∈ so ++ facts, Holds S a t :=
    fun hs t ht => (List.mem_append.1 ht).elim (hs t) (hf t)
  have top : ∀ {so no u k}, Tops Cap Uncap facts so no u k → (∀ q ∈ so, Holds S a q) →
      (∀ q ∈ no, ¬ Holds S a q) → Under k (eval S a u fun _ => default) := by
    intro so no u k h hs hn
    cases h with
    | so ht hy hc => exact cap _ _ _ hc (said hy hs hn (all hs _ ht))
    | no hq hc => exact uncap _ _ _ hc (hn _ hq)
  induction hz with
  | lit ht => intro _ _; exact (lit _ _ ht).1
  | told ht hy hl hk => intro hs hn; exact ⟨low _ _ hl (said hy hs hn (all hs _ ht)), top hk hs hn⟩
  | @less so no u h k _ hk ih =>
      intro hs hn
      refine ⟨(ih hs hn).1, ?_⟩
      rcases Nat.le_total h k with hle | hle
      · rw [Nat.min_eq_left hle]; exact (ih hs hn).2
      · rw [Nat.min_eq_right hle]; exact top hk hs hn
  | @ite so no c x y h k _ _ ix iy =>
      intro hs hn
      simp only [eval, evals]
      by_cases hc : Holds S a c
      · rw [yes _ _ _ _ hc]
        have := ix (also hc hs) hn
        exact ⟨this.1, wider _ _ _ this.2 (Nat.le_max_left _ _)⟩
      · rw [not _ _ _ _ hc]
        have := iy hs (also hc hn)
        exact ⟨this.1, wider _ _ _ this.2 (Nat.le_max_right _ _)⟩
  | two _ _ hg ix iy =>
      intro hs hn
      simp only [eval, evals]
      exact gives _ _ _ _ _ _ _ hg (by simpa using ix hs hn) (by simpa using iy hs hn)
  | first _ hg ix =>
      intro hs hn; simp only [eval, evals]
      exact gives _ _ _ _ _ _ _ hg (by simpa using ix hs hn) (by simp)
  | second _ hg iy =>
      intro hs hn; simp only [eval, evals]
      exact gives _ _ _ _ _ _ _ hg (by simp) (by simpa using iy hs hn)
  | by_lit _ ht hb ix =>
      intro hs hn; simp only [eval, evals]
      exact byLit _ _ _ _ _ _ _ hb (ix hs hn) (lit _ _ ht).2
  | split hf ht ha hy hm ix =>
      intro hs hn; simp only [eval, evals]
      exact splits _ _ _ _ _ hf (ix hs hn) (more _ _ hm (said hy hs hn (all hs _ ha)))

/-! ### What the elements of a buffer are -/

/-- `filled`: by the facts, each element of the buffer is on one side of a
literal, where the conditions `so` hold and `no` do not. `Past` is `within`:
that a value is, which is `AtMost` with the literal for the one or for the
other. `Said` is `said`: the contract says it of a buffer. -/
inductive Filled (ite store broad : Op) (Past : List Term → List Term → Term → Prop)
    (Said : Term → Prop) : List Term → List Term → Term → Prop where
  | said {so no a} : Said a → Filled ite store broad Past Said so no a
  | broad {so no z} : Past so no z → Filled ite store broad Past Said so no (.app broad [z])
  | store {so no a i z} : Past so no z → Filled ite store broad Past Said so no a →
      Filled ite store broad Past Said so no (.app store [a, i, z])
  | ite {so no c a b} : Filled ite store broad Past Said (c :: so) no a →
      Filled ite store broad Past Said so (c :: no) b →
      Filled ite store broad Past Said so no (.app ite [c, a, b])

/-- Elements.pia: an element of a buffer is as each value stored there is, and
as the buffer it was made of keeps to. `sel` reads an element: of one stored
to, the value stored or the one there before. `Q` is what is asked of a value,
such as that it is no less than some literal, and `past` is `at_most_sound`
then. An element read by a term is one of these, which is how a definition that
asks for a range has it of what a function reads (`keeps_to`). -/
theorem filled_sound (S : Sem U) {ite store broad : Op} {Past : List Term → List Term → Term → Prop}
    {Said : Term → Prop} (sel : U → U → U) (Q : U → Prop)
    (yes : ∀ c x y e, S.yes (c e) → S.op ite [c, x, y] e = x e)
    (not : ∀ c x y e, ¬ S.yes (c e) → S.op ite [c, x, y] e = y e)
    (stored : ∀ b i z e j, sel (S.op store [b, i, z] e) j = z e ∨ sel (S.op store [b, i, z] e) j = sel (b e) j)
    (same : ∀ z e j, sel (S.op broad [z] e) j = z e)
    (a : Asg U)
    (past : ∀ {so no z}, Past so no z → (∀ q ∈ so, Holds S a q) → (∀ q ∈ no, ¬ Holds S a q) →
      Q (eval S a z fun _ => default))
    (hs : ∀ b, Said b → ∀ j, Q (sel (eval S a b fun _ => default) j))
    {so no : List Term} {b : Term} (h : Filled ite store broad Past Said so no b) :
    (∀ q ∈ so, Holds S a q) → (∀ q ∈ no, ¬ Holds S a q) → ∀ j,
      Q (sel (eval S a b fun _ => default) j) := by
  have more : ∀ {P : Term → Prop} {c : Term} {qs : List Term}, P c → (∀ q ∈ qs, P q) → ∀ q ∈ c :: qs, P q := by
    intro P c qs hc hq q hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hc
    · exact hq q hm
  induction h with
  | said hb => intro _ _; exact hs _ hb
  | broad hz => intro hs hn j; simp only [eval, evals, same]; exact past hz hs hn
  | store hz _ ih =>
      intro hs hn j
      simp only [eval, evals]
      rcases stored (eval S a _) (eval S a _) (eval S a _) (fun _ => default) j with h | h
      · rw [h]; exact past hz hs hn
      · rw [h]; exact ih hs hn j
  | @ite so no c x y _ _ ix iy =>
      intro hs hn j
      by_cases hc : Holds S a c
      · simp only [eval, evals, yes _ (eval S a x) (eval S a y) _ hc]; exact ix (more hc hs) hn j
      · simp only [eval, evals, not _ (eval S a x) (eval S a y) _ hc]; exact iy hs (more hc hn) j

/-- `led` (tools/pia-check/Elements.pia): a condition `p` that holds says that
z is no less than v, which is no less than the literal n, so neither is z: a
loop's variable is no less than where the loop starts. With `AtMost` turned
round it is the same of the greatest. -/
theorem led_sound (S : Sem U) {le : Op} {a : Asg U} {p n v z : Term}
    (trans : ∀ x y w e, S.yes (S.op le [x, y] e) → S.yes (S.op le [y, w] e) → S.yes (S.op le [x, w] e))
    (hp : Holds S a p) (hw : Within p (.app le [v, z])) (hv : Holds S a (.app le [n, v])) :
    Holds S a (.app le [n, z]) := by
  have h := within_sound S a hw hp
  simp only [Holds, eval, evals] at h hv ⊢
  exact trans _ _ _ _ hv h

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
  refine ⟨⟨[], [zero (.con 0)], [], (· = 0)⟩, .con, ?_, rfl, by simp [Closed], ?_, fun _ => 1, ?_⟩
  · intro a
    refine ⟨fun c => if c = 0 then 0 else a c, by simp_all, by simp, ?_⟩
    simp [holds_zero]
  · intro c d v hc hd _ _; exact hc.trans hd.symm
  · rintro ⟨b, hb, h⟩
    have := (holds_zero b 0).1 (by simpa [put, puts, zero] using h (zero (.con 0)) (by simp))
    simp [hb 0] at this

/-- Two results, 0 and not 0, that stand for one new value. -/
theorem apart_needed : ∃ K s, Meets num K ∧ K.pre = [] ∧ (∀ c, Closed (s c)) ∧
    (∀ c, K.made c → ∃ v, s c = .con v ∧ v = 5) ∧ Broken K s (· = 5) := by
  refine ⟨⟨[], [zero (.con 0), some_ (.con 1)], [], fun c => c = 0 ∨ c = 1⟩, fun _ => .con 5,
    ?_, rfl, by simp [Closed], by simp, fun _ => 0, ?_⟩
  · intro a
    refine ⟨fun c => if c = 0 then 0 else if c = 1 then 1 else a c, ?_, by simp, ?_⟩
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
  refine ⟨⟨[zero (.con 0)], [zero (.con 0)], [], fun _ => False⟩, .con, ?_, ?_, fun _ h => h,
    fun _ => 1, ?_⟩
  · intro a; exact ⟨a, fun _ _ => rfl, by simp, fun h => h⟩
  · exact ⟨by simp [Closed], by simp [Free], by simp, by simp⟩
  · rintro ⟨b, hb, h⟩
    have := (holds_zero b 0).1 (by simpa [put, puts, zero] using h (zero (.con 0)) (by simp))
    simp [hb 0] at this

/-- A parameter's constant with the term of another: from y = 0, that x is. -/
theorem own_needed : ∃ (K : Contract) (s : Nat → Term), (∀ c, Closed (s c)) ∧
    (∀ a, (∀ r ∈ K.pre, Holds num a r) → ∀ q ∈ K.post, Holds num a (put s q)) ∧ ¬ Meets num K := by
  refine ⟨⟨[zero (.con 1)], [zero (.con 0)], [], fun _ => False⟩, fun _ => .con 1,
    by simp [Closed], ?_, ?_⟩
  · intro a h q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact h (zero (.con 1)) (by simp)
  · intro h
    obtain ⟨b, hb, _, hq⟩ := h fun c => if c = 1 then 0 else 1
    have := (holds_zero b 0).1 (hq (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact (holds_zero b 1).2 (by simp [hb 1])) _ (by simp))
    simp [hb 0] at this

/-- An argument that is a quantifier's variable: from x = 0, that every x is. -/
theorem closed_needed : ∃ K s, Meets num K ∧ (∀ c, ¬ K.made c) ∧
    (∀ a, ∀ r ∈ K.pre, Holds num a (put s r)) ∧ Broken K s (fun _ => False) := by
  refine ⟨⟨[zero (.con 0)], [every (.con 0)], [], fun _ => False⟩, fun _ => .var 0, ?_, by simp, ?_,
    fun _ => 0, ?_⟩
  · intro a
    refine ⟨a, fun _ _ => rfl, by simp, ?_⟩
    intro h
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

/-- One name given two values: no values meet both. -/
theorem once_needed : ∃ ds : List (Nat × Term), (∀ d ∈ ds, d.1 = 5 ∧ Free (· = 5) d.2) ∧
    ¬ ∃ a : Asg Nat, ∀ d ∈ ds, a d.1 = eval num a d.2 (fun _ => default) := by
  refine ⟨[(5, .app .tru []), (5, zero (.app .tru []))], by simp [Free, Frees, zero], ?_⟩
  rintro ⟨a, h⟩
  have h1 := h (5, .app .tru []) (by simp)
  have h2 := h (5, zero (.app .tru [])) (by simp)
  simp [zero, eval, evals, num] at h1 h2
  omega

/-- A claim that reads a name: proved where the name is 0, it fails where it is
not. -/
theorem clear_needed : ∃ (ds : List (Nat × Term)) (q : Term), Names (· = 5) ds ∧
    (∀ a : Asg Nat, (∀ d ∈ ds, a d.1 = eval num a d.2 (fun _ => default)) → Holds num a q) ∧
    ∃ a, ¬ Holds num a q := by
  refine ⟨[(5, zero (.app .tru []))], zero (.con 5),
    .cons .nil rfl (by simp [Free, Frees, zero]) (by simp), ?_, fun _ => 1, ?_⟩
  · intro a h
    have := h (5, zero (.app .tru [])) (by simp)
    exact (holds_zero a 5).2 (by simpa [zero, eval, evals, num] using this)
  · exact fun h => absurd ((holds_zero _ 5).1 h) (by simp)

/-- A body that assumes its argument is 0, under a contract that does not ask
for it: its claim fails at a call that gives 1. -/
theorem entry_needed : ∃ (asks facts : List Term) (q : Term) (s : Nat → Term),
    (∀ a : Asg Nat, (∀ t ∈ facts, Holds num a t) → Holds num a q) ∧
    ∃ b, (∀ t ∈ asks, Holds num b (put s t)) ∧ ¬ Holds num b (put s q) := by
  refine ⟨[], [zero (.con 0)], zero (.con 0), .con, fun _ h => h _ (by simp), fun _ => 1,
    by simp, ?_⟩
  simp only [put, puts, zero]
  exact fun h => absurd ((holds_zero _ 0).1 h) (by simp)

/-- An axiom that names a constant: true of one value, and not of another. -/
theorem bare_needed : ∃ t : Term, ∃ a b : Asg Nat, Holds num a t ∧ ¬ Holds num b t :=
  ⟨zero (.con 0), fun _ => 0, fun _ => 1, (holds_zero _ 0).2 rfl,
    fun h => absurd ((holds_zero _ 0).1 h) (by simp)⟩

/-- A clause that has a quantifier, and a term put for its constant that reads
the quantifier's variable: what is so of every value is not so of the term. -/
theorem flat_needed : ∃ (M : Meaning) (s : Nat → Term), Means num M ∧
    M.asks = [] ∧ ¬ Holds num (fun _ => 0) (put s M.says) := by
  refine ⟨⟨[], .app .imp [zero (.con 0), every (.con 0)]⟩, fun _ => .var 0, ?_, rfl, ?_⟩
  · intro a _
    by_cases h : a 0 = 0 <;> simp [Holds, zero, every, eval, evals, num, h]
  · simp [Holds, zero, every, put, puts, eval, evals, num]
    exact ⟨1, by decide⟩

/-- The loop of the examples: constant 0 starts as 1. -/
def from_one (next : Term) : Loop :=
  ⟨(· = 0), fun c => if c = 0 then .app .tru [] else .con c, fun c => if c = 0 then next else .con c⟩

/-- With no goal of what an iteration leaves: 0 is not 0 on entry, and is after
one iteration. -/
theorem left_needed : ∃ (L : Loop) (x : Inv), L.Fits ∧
    Enters num L (fun _ => False) [] x ∧
    ∃ a b, Reached num L (fun _ => False) (fun _ => True) a b ∧ ¬ Holds num b x.fact := by
  refine ⟨from_one (zero (.app .tru [])), ⟨.app .tru [], some_ (.con 0), .app .tru []⟩, ?_, ?_,
    fun _ => 0, _, .round .start ⟨fun _ _ => rfl, trivial⟩, ?_⟩
  · constructor <;> intro c <;> by_cases h : c = 0 <;>
      simp [from_one, h, zero, Closed, Closeds]
  · refine ⟨fun _ => id, by simp [Free, Frees], ?_, ?_⟩
    · simp [from_one, some_, put, puts, Free, Frees]
    · intro a _
      simp [Holds, on, from_one, some_, put, puts, eval, evals, num]
  · simp [Holds, Inv.fact, on, from_one, some_, zero, at_, eval, evals, num]

/-- A constant that the body gives a value, in a fact taken to be from before
the loop: the goals prove the invariant from it, and it fails. -/
theorem kept_needed : ∃ (L : Loop) (before : Term) (x : Inv), L.Fits ∧
    (∀ a, Holds num a before → Holds num a (on [x.enters] (put L.first x.says))) ∧
    (∀ m, Holds num m before → Holds num m (put L.next x.says)) ∧
    ∃ a b, Holds num a before ∧ Reached num L (· = 1) (fun _ => True) a b ∧
      ¬ Holds num b x.fact := by
  refine ⟨from_one (.con 0), zero (.con 1), ⟨.app .tru [], zero (.con 1), .app .tru []⟩, ?_, ?_, ?_,
    fun c => if c = 1 then 0 else 1, _, (holds_zero _ 1).2 rfl,
    .round .start (m := fun _ => 1) ⟨fun c hc => ?_, trivial⟩, ?_⟩
  · constructor <;> intro c <;> by_cases h : c = 0 <;> simp [from_one, h, Closed, Closeds]
  · intro a h
    simpa [Holds, on, from_one, zero, put, puts, eval, evals, num] using h
  · intro m h
    simpa [Holds, from_one, zero, put, puts, eval, evals, num] using h
  · by_cases h : c = 0 <;> simp_all [at_, from_one, eval, num]
  · simp [Holds, Inv.fact, on, from_one, zero, at_, eval, evals, num]

/-- A goal on entry on a path that is not taken proves nothing of the loop. -/
theorem lead_needed : ∃ (L : Loop) (x : Inv), L.Fits ∧
    (∀ a, Holds num a (on [x.enters] (put L.first x.says))) ∧
    (∀ m, Holds num m x.fact → Holds num m (put L.next x.says)) ∧
    ∃ a b, Reached num L (fun _ => False) (fun _ => True) a b ∧ ¬ Holds num b x.fact := by
  refine ⟨from_one (.con 0), ⟨.app .tru [], zero (.con 0), zero (.app .tru [])⟩, ?_, ?_, ?_,
    fun _ => 0, _, .start, ?_⟩
  · constructor <;> intro c <;> by_cases h : c = 0 <;> simp [from_one, h, Closed, Closeds]
  · intro a; simp [Holds, on, zero, eval, evals, num]
  · intro m h
    simpa [Holds, Inv.fact, on, from_one, zero, put, puts, eval, evals, num] using h
  · simp [Holds, Inv.fact, on, from_one, zero, at_, eval, evals, num]

/-- A constant that a call gives a value, taken for one that the loop changes:
goals of other values say it is not 0, and the call makes it 0. -/
theorem unsaid_needed : ∃ (L : Loop) (x : Inv) (k : Nat) (e : Term), L.Fits ∧ L.changes k ∧
    (∀ a, Holds num a (put L.first x.says)) ∧ (∀ a, Holds num a (put L.next x.says)) ∧
    ∃ m, m k = eval num m e (fun _ => default) ∧ ¬ Holds num m x.fact := by
  refine ⟨from_one (.app .tru []), ⟨.app .tru [], some_ (.con 0), .app .tru []⟩, 0,
    zero (.app .tru []), ?_, rfl, ?_, ?_, fun _ => 0, ?_, ?_⟩
  · constructor <;> intro c <;> by_cases h : c = 0 <;> simp [from_one, h, Closed, Closeds]
  · intro a; simp [Holds, from_one, some_, put, puts, eval, evals, num]
  · intro a; simp [Holds, from_one, some_, put, puts, eval, evals, num]
  · simp [zero, eval, evals, num]
  · simp [Holds, Inv.fact, on, some_, eval, evals, num]

/-- The goals of an invariant for a loop that leaves the constant as it is say
nothing of a loop that makes it 0: the values that a constant starts as and that
a round leaves have to be those of what it stands for. -/
theorem turned_needed : ∃ (L L' : Loop) (x : Inv), L.Fits ∧ L'.Fits ∧
    (∀ c, L.changes c ↔ L'.changes c) ∧
    (∀ a, Holds num a (put L.first x.says)) ∧
    (∀ m, Holds num m x.fact → Holds num m (put L.next x.says)) ∧
    ∃ a b, Reached num L' (fun _ => False) (fun _ => True) a b ∧ ¬ Holds num b x.fact := by
  refine ⟨from_one (.con 0), from_one (zero (.app .tru [])),
    ⟨.app .tru [], some_ (.con 0), .app .tru []⟩, ?_, ?_, fun _ => Iff.rfl, ?_, ?_,
    fun _ => 0, _, .round .start ⟨fun _ _ => rfl, trivial⟩, ?_⟩
  · constructor <;> intro c <;> by_cases h : c = 0 <;> simp [from_one, h, Closed, Closeds]
  · constructor <;> intro c <;> by_cases h : c = 0 <;>
      simp [from_one, h, zero, Closed, Closeds]
  · intro a; simp [Holds, from_one, some_, put, puts, eval, evals, num]
  · intro m h
    simpa [Holds, Inv.fact, on, from_one, some_, put, puts, eval, evals, num] using h
  · simp [Holds, Inv.fact, on, from_one, some_, zero, at_, eval, evals, num]

/-- A `for` loop from lo to hi, one step at a time, leaves its variable at hi, or
at lo where it does not run, and what starts at lo and goes up by one each round
is that too: so an invariant of it and of what else the loop carries holds of
what the two facts say the variable is after it. -/
theorem counted_sound {W : Type} (lo hi : Int) (I : W → Int → Prop) (v : Nat → W)
    (first : I (v 0) lo)
    (next : ∀ m : Nat, lo + m < hi → I (v m) (lo + m) → I (v (m + 1)) (lo + m + 1)) :
    ∃ k, (¬ lo < hi → k = lo) ∧ (lo < hi → k = hi) ∧ I (v (hi - lo).toNat) k := by
  have all : ∀ m : Nat, m ≤ (hi - lo).toNat → I (v m) (lo + m) := by
    intro m
    induction m with
    | zero => intro _; simpa using first
    | succ m ih =>
      intro hm
      have := next m (by omega) (ih (by omega))
      simpa [Int.add_assoc] using this
  exact ⟨lo + (hi - lo).toNat, by omega, by omega, all _ (Nat.le_refl _)⟩

/-- So it does by steps of d: it leaves its variable at the first number no less
than hi that is a whole number of steps from lo. -/
theorem counted_by_sound {W : Type} (lo hi d : Int) (hd : 0 < d) (I : W → Int → Prop) (v : Nat → W)
    (first : I (v 0) lo)
    (next : ∀ m : Nat, lo + d * m < hi → I (v m) (lo + d * m) → I (v (m + 1)) (lo + d * m + d)) :
    ∃ k m, (¬ lo < hi → k = lo) ∧ (lo < hi → hi ≤ k ∧ k - hi < d ∧ (k - lo).tmod d = 0) ∧ I (v m) k := by
  by_cases h : lo < hi
  · let n : Nat := ((hi - lo + d - 1) / d).toNat
    have h0 : 0 ≤ (hi - lo + d - 1) / d := Int.ediv_nonneg (by omega) (by omega)
    have hn : (n : Int) = (hi - lo + d - 1) / d := Int.toNat_of_nonneg h0
    have e1 : d * n ≤ hi - lo + d - 1 := by rw [hn]; exact Int.mul_ediv_self_le (by omega)
    have e2 : hi - lo + d - 1 < d * n + d := by rw [hn]; exact Int.lt_mul_ediv_self_add hd
    have all : ∀ m : Nat, m ≤ n → I (v m) (lo + d * m) := by
      intro m
      induction m with
      | zero => intro _; simpa using first
      | succ m ih =>
        intro hm
        have hle : d * ((m : Int) + 1) ≤ d * n := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_add, Int.mul_one] at hle
        have := next m (by omega) (ih (by omega))
        simpa [Int.mul_add, Int.add_assoc] using this
    refine ⟨lo + d * n, n, fun g => absurd h g, fun _ => ⟨by omega, by omega, ?_⟩, all n (Nat.le_refl _)⟩
    have : lo + d * n - lo = d * n := by omega
    rw [this]; exact Int.mul_tmod_right _ _
  · exact ⟨lo, 0, fun _ => rfl, fun g => absurd g h, first⟩

/-- An invariant that is proved of a name that stays as it is says nothing of
what the loop leaves its variable at, though no goal reads that name for
anything: here that 5 is at most it, where the loop ends at 1. -/
theorem counted_needed : ∃ (lo hi : Int) (I : Int → Prop) (a : Int),
    I a ∧ lo < hi ∧ ¬ I hi :=
  ⟨0, 1, fun k => 5 ≤ k, 1000, by decide, by decide, by decide⟩

/-- A constant that the iteration made, taken for one that the loop leaves as
it is: the test was not so of what it was there, and is of what it is. -/
theorem still_needed : ∃ (m b : Asg Nat) (c : Term), ¬ Holds num m c ∧
    ¬ Holds num b (.app .neg [c]) :=
  ⟨fun _ => 0, fun _ => 1, some_ (.con 0), by simp [holds_some],
    by simp [Holds, some_, eval, evals, num]⟩

end Pia.CallFacts
