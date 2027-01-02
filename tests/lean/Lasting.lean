/-
That a module's state has its invariant whenever code opens it
(tools/pia-check/Lasting.pia, ADR 0122).

`World` is what each state has. A program starts it as the functions that the
core file names give it, `begun`, and then takes steps: a read, or a call that
is passed some of the states, leaves the others alone and keeps the promise that
its contract makes of what it leaves (`Step`). `Reach` has each world that such
a run comes to, so each that a function may find when it opens a state.

A fact is a term over the states, and a promise is one over a call's buffers.
`Mirrors` is the checker's comparison of the two: the same operators over the
same constants, down to a buffer that is the state. `lasting_sound` is the rule:
where the start promises the fact, and each step that is passed a state of the
fact's group does too, the fact holds in every world of a run.

`start_needed`, `use_needed` and `group_needed` are what it does not do
without: the promise of the start, that of each call which may write, and that
the calls looked at are those that take any state the fact reads, not only one
of them. `open_needed` is why the fact has to read a state as it was when it was
opened: after a call that comes later in the same function, it may be another.

While a function that was passed a state runs, other code may open the state as
well, where the function calls code that it was given. `Run` is one run of such
a function, with the worlds that the others found when they opened the state, to
any depth. `Claimed` is the rule of tools/pia-check/Entered.pia: a goal says the
invariant right before each such call and at the end, and nothing between writes
the state. `opened_sound` shows that then whoever opens the state finds the
invariant, and that it holds after the call too. `goal_needed` is a run without
the goal where somebody finds another number.

In a copy of a generic function a goal has no terms, so tools/pia-check/Echoes.pia
compares the code that gives it with the code that gives the fact. `Same` is that
comparison, and `echoes_right` shows that the two give one value.

The last part is the rule of tools/pia-check/Forgets.pia. Code that may open a
state while a function has it may change it (`Ran`), where the proof goes on as
if it did not, until it forgets the state (`Thought`). `forgets_sound` shows that
the proof speaks of every run when nothing works on the state from that code to
where the proof forgets it, and `forget_needed` is a run that it misses when it
does not.

A state may hold slices, and a name for what is in them is for the state as it
was before one operation (tools/pia-check/Arrays.pia). `name_sound` is why it may
be read as the state was when it was opened, where no operation between the two
writes it, and `name_needed` is a write that makes the name wrong.
-/
namespace Pia.Lasting

abbrev World := Nat → Nat

/-- A term over buffers: states in a fact, what a call leaves in a promise. -/
inductive Term
  | lit (n : Nat)
  | buffer (b : Nat)
  | one (f : Nat) (a : Term)
  | two (f : Nat) (a b : Term)

/-- What the operators and the functions of a theory mean. -/
structure Means where
  one : Nat → Nat → Nat
  two : Nat → Nat → Nat → Nat

def Term.eval (m : Means) (w : Nat → Nat) : Term → Nat
  | .lit n => n
  | .buffer b => w b
  | .one f a => m.one f (a.eval m w)
  | .two f a b => m.two f (a.eval m w) (b.eval m w)

def Term.reads (s : Nat) : Term → Prop
  | .lit _ => False
  | .buffer b => b = s
  | .one _ a => a.reads s
  | .two _ a b => a.reads s ∨ b.reads s

/-- The promise `p` says of buffers what the fact `q` does of the states that
they are, by `is`. -/
inductive Mirrors (is : Nat → Option Nat) : Term → Term → Prop
  | lit {n} : Mirrors is (.lit n) (.lit n)
  | buffer {i s} : is i = some s → Mirrors is (.buffer i) (.buffer s)
  | one {f a b} : Mirrors is a b → Mirrors is (.one f a) (.one f b)
  | two {f a b c d} : Mirrors is a b → Mirrors is c d → Mirrors is (.two f a c) (.two f b d)

/-- A call: which state each of its buffers is, and what it promises of what it
leaves. -/
structure Call where
  is : Nat → Option Nat
  promise : Term

inductive Op
  | read
  | call (c : Call)

/-- `left` is what a call leaves in its buffers. -/
def Step (m : Means) (w w' : World) : Op → Prop
  | .read => w' = w
  | .call c => (∀ s, (∀ i, c.is i ≠ some s) → w' s = w s) ∧
      ∃ left : Nat → Nat, (∀ i s, c.is i = some s → left i = w' s) ∧ c.promise.eval m left = 1

/-- The worlds of a run of code with the operations `ops`. `start` is a call that
gives what the states start as. -/
inductive Reach (m : Means) (start : World → Prop) (ops : Op → Prop) : World → Prop
  | start {w} : start w → Reach m start ops w
  | step {w w' o} : Reach m start ops w → ops o → Step m w w' o → Reach m start ops w'

/-- The states start as what a function gives, which keeps its promise. -/
def Begun (m : Means) (c : Call) (w : World) : Prop :=
  ∃ left : Nat → Nat, (∀ i s, c.is i = some s → left i = w s) ∧ c.promise.eval m left = 1

/-- The checker's `quiet`: an operation that is passed a state of the fact
promises the fact. -/
def Quiet (fact : Term) : Op → Prop
  | .read => True
  | .call c => (∃ i s, c.is i = some s ∧ fact.reads s) → Mirrors c.is c.promise fact

theorem mirrors_eval {m : Means} {is : Nat → Option Nat} {left : Nat → Nat} {w : World}
    (h : ∀ i s, is i = some s → left i = w s) {p q : Term} (e : Mirrors is p q) :
    p.eval m left = q.eval m w := by
  induction e with
  | lit => rfl
  | buffer hi => exact h _ _ hi
  | one _ ih => simp only [Term.eval, ih]
  | two _ _ iha ihb => simp only [Term.eval, iha, ihb]

theorem same_eval {m : Means} {w w' : World} (t : Term) (h : ∀ s, t.reads s → w' s = w s) :
    t.eval m w' = t.eval m w := by
  induction t with
  | lit => rfl
  | buffer b => exact h b rfl
  | one f a ih => simp only [Term.eval, ih h]
  | two f a b iha ihb =>
    simp only [Term.eval, iha fun s r => h s (.inl r), ihb fun s r => h s (.inr r)]

theorem lasting_sound {m : Means} {fact : Term} {begin_ : Call} {ops : Op → Prop}
    (starts : Mirrors begin_.is begin_.promise fact) (steady : ∀ o, ops o → Quiet fact o)
    {w : World} (r : Reach m (Begun m begin_) ops w) : fact.eval m w = 1 := by
  induction r with
  | start h =>
    obtain ⟨left, same, kept⟩ := h
    rw [← mirrors_eval same starts]; exact kept
  | @step w w' o _ mem s ih =>
    cases o with
    | read => rw [show w' = w from s]; exact ih
    | call c =>
      obtain ⟨others, left, same, kept⟩ := s
      by_cases u : ∃ i s, c.is i = some s ∧ fact.reads s
      · rw [← mirrors_eval same (steady _ mem u)]; exact kept
      · rw [same_eval fact fun s r => others s fun i hi => u ⟨i, s, hi, r⟩]; exact ih

/-- Operator 0 of two is `=`, and the others are `≤`, as 1 or 0. -/
def plain : Means :=
  ⟨fun _ a => a, fun f a b => if (if f = 0 then a = b else a ≤ b) then 1 else 0⟩

/-- State 0 is 7. -/
def seven : Term := .two 0 (.buffer 0) (.lit 7)

def onto (s : Nat) : Nat → Option Nat := fun i => if i = 0 then some s else none

theorem onto_only {s i t : Nat} (h : onto s i = some t) : t = s := by
  unfold onto at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- A call that promises nothing of its one buffer, the state s. -/
def loose (s : Nat) : Call := ⟨onto s, .lit 1⟩

/-- Every call keeps the fact, but it does not hold at the start. -/
theorem start_needed : ∃ (begin_ : Call) (ops : Op → Prop) (w : World),
    (∀ o, ops o → Quiet seven o) ∧ Reach plain (Begun plain begin_) ops w ∧
    seven.eval plain w ≠ 1 :=
  ⟨loose 0, fun _ => False, fun _ => 0, fun _ h => h.elim,
    .start ⟨fun _ => 0, fun _ _ _ => rfl, rfl⟩, by decide⟩

/-- The fact holds at the start, but a call does not promise it. -/
theorem use_needed : ∃ (begin_ : Call) (ops : Op → Prop) (w : World),
    Mirrors begin_.is begin_.promise seven ∧ Reach plain (Begun plain begin_) ops w ∧
    seven.eval plain w ≠ 1 := by
  refine ⟨⟨onto 0, seven⟩, fun o => o = .call (loose 0), fun s => if s = 0 then 0 else 7,
    .two (.buffer rfl) .lit, ?_, by decide⟩
  exact .step (w := fun _ => 7) (.start ⟨fun _ => 7, fun _ _ _ => rfl, rfl⟩) rfl
    ⟨fun s h => ite_eq_right (by intro e; exact h 0 (by rw [e]; rfl)), fun _ => 0,
      fun i s h => by rw [onto_only h]; rfl, rfl⟩

/-- States 0 and 1 are the same. -/
def alike : Term := .two 0 (.buffer 0) (.buffer 1)

/-- Every call that takes state 0 promises the fact, but one takes state 1. -/
theorem group_needed : ∃ (begin_ : Call) (ops : Op → Prop) (w : World),
    Mirrors begin_.is begin_.promise alike ∧
    (∀ c, ops (.call c) → (∃ i, c.is i = some 0) → Mirrors c.is c.promise alike) ∧
    Reach plain (Begun plain begin_) ops w ∧ alike.eval plain w ≠ 1 := by
  refine ⟨⟨some, alike⟩, fun o => o = .call (loose 1), fun s => if s = 1 then 0 else 7,
    .two (.buffer rfl) (.buffer rfl), ?_, ?_, by decide⟩
  · intro c h ⟨i, hi⟩
    cases h
    exact absurd (onto_only hi) (by decide)
  · exact .step (w := fun _ => 7) (.start ⟨fun _ => 7, fun _ _ h => by cases h; rfl, rfl⟩) rfl
      ⟨fun s h => ite_eq_right (by intro e; exact h 0 (by rw [e]; rfl)), fun _ => 0,
        fun i s h => by rw [onto_only h]; rfl, rfl⟩

/-- State 0 is no more than 9. -/
def small : Term := .two 1 (.buffer 0) (.lit 9)

/-- A call that keeps the fact may still leave another number in the state, so
what is read after it is not what the state had when it was opened. -/
theorem open_needed : ∃ (o : Op) (w w' : World),
    Quiet small o ∧ Step plain w w' o ∧ small.eval plain w = 1 ∧ w' 0 ≠ w 0 :=
  ⟨.call ⟨onto 0, small⟩, fun _ => 7, fun s => if s = 0 then 3 else 7,
    fun _ => .two (.buffer rfl) .lit,
    ⟨fun s h => ite_eq_right (by intro e; exact h 0 (by rw [e]; rfl)), fun _ => 3,
      fun i s h => by rw [onto_only h]; rfl, by decide⟩,
    by decide, by decide⟩

/-- What a function that was passed a state does: write it, show a goal that its
invariant holds, run code that may open it, or anything else. -/
inductive Act
  | write
  | goal
  | other
  | rest

/-- A run from one world to another, with the worlds that the code it ran found
when it opened the state. A goal is proved, so it holds where a run comes to it.
Code that may open the state does so any number of times, and each time a
function with one of `bodies` is passed it. -/
inductive Run (inv : World → Prop) (bodies : List Act → Prop) :
    List Act → World → World → List World → Prop
  | done {w} : Run inv bodies [] w w []
  | write {acts w w' e seen} : Run inv bodies acts w' e seen → Run inv bodies (.write :: acts) w e seen
  | goal {acts w e seen} : inv w → Run inv bodies acts w e seen → Run inv bodies (.goal :: acts) w e seen
  | rest {acts w e seen} : Run inv bodies acts w e seen → Run inv bodies (.rest :: acts) w e seen
  | back {acts w e seen} : Run inv bodies acts w e seen → Run inv bodies (.other :: acts) w e seen
  | opens {acts body w w' e seen seen'} : bodies body → Run inv bodies body w w' seen →
      Run inv bodies (.other :: acts) w' e seen' →
      Run inv bodies (.other :: acts) w e (w :: seen ++ seen')

/-- A goal comes before each act that may open the state, and before the end,
and no write is in between. `known` is whether the last was a goal. -/
def Claimed : Prop → List Act → Prop
  | known, [] => known
  | _, .write :: acts => Claimed False acts
  | _, .goal :: acts => Claimed True acts
  | known, .rest :: acts => Claimed known acts
  | known, .other :: acts => known ∧ Claimed True acts

/-- Whoever opens the state finds its invariant, and it holds at the end. With
`acts` no more than `.other`, that is so right after such code ran. -/
theorem opened_sound {inv : World → Prop} {bodies : List Act → Prop}
    (each : ∀ b, bodies b → Claimed True b) {acts : List Act} {w e : World} {seen : List World}
    (r : Run inv bodies acts w e seen) :
    ∀ known : Prop, Claimed known acts → (known → inv w) → inv e ∧ ∀ v ∈ seen, inv v := by
  induction r with
  | done => exact fun _ c h => ⟨h c, fun _ m => nomatch m⟩
  | write _ ih => exact fun _ c _ => ih False c False.elim
  | goal i _ ih => exact fun _ c _ => ih True c fun _ => i
  | rest _ ih => exact fun k c h => ih k c h
  | back _ ih => exact fun _ c h => ih True c.2 fun _ => h c.1
  | @opens acts body w w' e seen seen' b _ _ inner outer =>
    intro k c h
    have i := inner True (each body b) fun _ => h c.1
    have o := outer True ⟨trivial, c.2⟩ fun _ => i.1
    refine ⟨o.1, fun v m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact h c.1
    · exact (List.mem_append.mp m).elim (i.2 v) (o.2 v)

/-- A function that writes the state and then runs such code, and shows no more
than that the invariant holds at the end. -/
theorem goal_needed : ∃ (inv : World → Prop) (bodies : List Act → Prop) (w e v : World)
    (seen : List World), (∀ b, bodies b → Claimed True b) ∧ inv w ∧
    Run inv bodies [.write, .other, .write, .goal] w e seen ∧ v ∈ seen ∧ ¬ inv v := by
  have short (w : World) : Run (fun w => w 0 = 7) (fun b => b = [.write, .goal]) [.write, .goal] w (fun _ => 7) [] :=
    .write (.goal rfl .done)
  exact ⟨fun w => w 0 = 7, fun b => b = [.write, .goal], fun _ => 7, fun _ => 7, fun _ => 0, _,
    fun b h => by rw [h]; exact trivial, rfl,
    .write (w' := fun _ => 0) (.opens (body := [.write, .goal]) rfl (short _) (.back (short _))),
    .head _, by decide⟩

/-- What gives a value of a function: a constant, a read of a state, or something
that gives the same for the same operands. -/
inductive Made
  | const (n : Nat)
  | read (s : Nat)
  | one (f a : Nat)
  | two (f a b : Nat)

/-- The values of a function are those that its code gives, where each read of a
state finds `w`. -/
def Gives (m : Means) (w : World) (code : Nat → Made) (val : Nat → Nat) : Prop :=
  ∀ v, val v = match code v with
    | .const n => n
    | .read s => w s
    | .one f a => m.one f (val a)
    | .two f a b => m.two f (val a) (val b)

/-- Value p of one function and q of another are worked out alike. -/
inductive Same (c d : Nat → Made) : Nat → Nat → Prop
  | const {p q n} : c p = .const n → d q = .const n → Same c d p q
  | read {p q s} : c p = .read s → d q = .read s → Same c d p q
  | one {p q f a b} : c p = .one f a → d q = .one f b → Same c d a b → Same c d p q
  | two {p q f a b a' b'} : c p = .two f a b → d q = .two f a' b' → Same c d a a' →
      Same c d b b' → Same c d p q

theorem echoes_right {m : Means} {w : World} {c d : Nat → Made} {x y : Nat → Nat}
    (hc : Gives m w c x) (hd : Gives m w d y) {p q : Nat} (h : Same c d p q) : x p = y q := by
  induction h with
  | const e e' => rw [hc, hd, e, e']
  | read e e' => rw [hc, hd, e, e']
  | one e e' _ ih => rw [hc, hd, e, e']; simp only [ih]
  | two e e' _ _ i j => rw [hc, hd, e, e']; simp only [i, j]

/-- What matters to one state: an operation reads it and may leave something
else there, runs code that may open it, or only says that the proof forgets it. -/
inductive Part
  | work (f : Nat → Nat)
  | opens
  | forget
  | rest

/-- A run, and what each operation that works on the state reads. -/
inductive Ran : List Part → Nat → List Nat → Prop
  | done {s} : Ran [] s []
  | work {ps f s reads} : Ran ps (f s) reads → Ran (.work f :: ps) s (s :: reads)
  | opens {ps s s' reads} : Ran ps s' reads → Ran (.opens :: ps) s reads
  | forget {ps s reads} : Ran ps s reads → Ran (.forget :: ps) s reads
  | rest {ps s reads} : Ran ps s reads → Ran (.rest :: ps) s reads

/-- The same as the proof takes it. -/
inductive Thought : List Part → Nat → List Nat → Prop
  | done {s} : Thought [] s []
  | work {ps f s reads} : Thought ps (f s) reads → Thought (.work f :: ps) s (s :: reads)
  | opens {ps s reads} : Thought ps s reads → Thought (.opens :: ps) s reads
  | forget {ps s s' reads} : Thought ps s' reads → Thought (.forget :: ps) s reads
  | rest {ps s reads} : Thought ps s reads → Thought (.rest :: ps) s reads

/-- Nothing works on the state from where it may change to where it is
forgotten. `owed` is whether it still has to be. -/
def Forgets : Prop → List Part → Prop
  | owed, [] => ¬ owed
  | owed, .work _ :: ps => ¬ owed ∧ Forgets False ps
  | _, .opens :: ps => Forgets True ps
  | _, .forget :: ps => Forgets False ps
  | owed, .rest :: ps => Forgets owed ps

theorem forgets_sound {ps : List Part} {s : Nat} {reads : List Nat} (r : Ran ps s reads) :
    ∀ (owed : Prop) (t : Nat), Forgets owed ps → (¬ owed → t = s) → Thought ps t reads := by
  induction r with
  | done => exact fun _ _ _ _ => .done
  | work _ ih =>
    intro _ t h e
    obtain rfl := e h.1
    exact .work (ih False _ h.2 fun _ => rfl)
  | opens _ ih => exact fun _ t h _ => .opens (ih True t h fun n => absurd trivial n)
  | @forget _ s _ _ ih => exact fun _ _ h _ => .forget (ih False s h fun _ => rfl)
  | rest _ ih => exact fun o t h e => .rest (ih o t h e)

theorem forget_needed : ∃ (ps : List Part) (s : Nat) (reads : List Nat),
    Ran ps s reads ∧ ¬ Thought ps s reads :=
  ⟨[.opens, .work id], 0, [1], .opens (.work .done), fun h => by cases h with | opens h => cases h⟩

/-- What a state has before each operation, the first one at 0. An operation is
`none` where it does not write the state. -/
def before (ops : Nat → Option Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | n + 1 => (ops n).getD (before ops s n)

/-- Nothing from a up to b writes the state. -/
def Unwritten (ops : Nat → Option Nat) (a b : Nat) : Prop := ∀ n, a ≤ n → n < b → ops n = none

/-- What is worked out of the state, such as the contents of a slice in it. -/
theorem name_sound {ops : Nat → Option Nat} {s a b : Nat} (le : a ≤ b) (q : Unwritten ops a b)
    (reads : Nat → Nat) : reads (before ops s b) = reads (before ops s a) := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            rfl
  | succ n ih =>
    by_cases h : a = n + 1
    · subst h; rfl
    · have e : ops n = none := q n (by omega) (by omega)
      rw [before, e]
      exact ih (by omega) fun m l r => q m l (by omega)

theorem name_needed : ∃ (ops : Nat → Option Nat) (s a b : Nat),
    a ≤ b ∧ before ops s b ≠ before ops s a :=
  ⟨fun _ => some 1, 0, 0, 1, by decide, by decide⟩

end Pia.Lasting
