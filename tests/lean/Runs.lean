/-
The facts of a goal about two runs (tools/pia-check/Runs.pia, ADR 0122).

A `tells` clause claims that where two runs are told the same, what a call tells
is the same (ADR 0104). The goal of it has the facts of the function twice. The
second time a constant `const pia_3` that the runs may differ in is `again const
pia_3`, and one that they share, `shared`, is itself.

`Copied` is the checker's comparison of a fact with its copy: the same operators
over the same literals, down to a constant that is shared or has become its own
`again`. `repeated_sound` is the rule: a copy of what each run says holds of the
second of any two runs that share those constants. `alone_sound` is why the
other goals of the function, which speak of one run, may have these facts too:
they hold of a run and itself, whatever is shared. `told_sound` is the same for
the fact that both runs are told what a clause names, which only the goal about
two runs assumes of others.

`name_needed` and `share_needed` are what the rule does not do without: that a
constant becomes its own `again` and no other's, and that one which stays as it
is has one value in both runs. The checker proves the first. The second it takes
on piac's word.

`asks_sound` is the rule for the goal itself (tools/pia-check/Telling.pia). It
asks for two runs that both reach a call, as the parts of `p` and of `q` say, in
which some value of a list differs. Each part of `q` is one of `p`, or its copy. Where there are none, all that the list has is the same
in any two runs that reach it. `turned_sound` is that of a yes or no the goal may
ask for one that is so in the first run and not in the second: two runs that
differ are such a pair one way round. `all_needed` is why the list has to have each
value that the call tells.
-/
namespace Pia.Runs

abbrev Run := Nat → Nat

/-- A constant of the first run, or the second run's own. -/
inductive Name
  | first (n : Nat)
  | again (n : Nat)

inductive Term
  | lit (n : Nat)
  | name (x : Name)
  | one (f : Nat) (a : Term)
  | two (f : Nat) (a b : Term)

/-- What the operators mean. -/
structure Means where
  one : Nat → Nat → Nat
  two : Nat → Nat → Nat → Nat

/-- What a constant is when the runs are `a` and `b`. -/
def pair (a b : Run) : Name → Nat
  | .first n => a n
  | .again n => b n

def Term.eval (m : Means) (v : Name → Nat) : Term → Nat
  | .lit n => n
  | .name x => v x
  | .one f a => m.one f (a.eval m v)
  | .two f a b => m.two f (a.eval m v) (b.eval m v)

/-- The term `q` says of the second run what `p` does of the first. -/
inductive Copied (shared : Nat → Prop) : Term → Term → Prop
  | lit {n} : Copied shared (.lit n) (.lit n)
  | same {n} : shared n → Copied shared (.name (.first n)) (.name (.first n))
  | other {n} : Copied shared (.name (.first n)) (.name (.again n))
  | one {f p q} : Copied shared p q → Copied shared (.one f p) (.one f q)
  | two {f p q r s} : Copied shared p q → Copied shared r s →
      Copied shared (.two f p r) (.two f q s)

theorem copied_eval {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a b c : Run) (agree : ∀ n, shared n → a n = b n) :
    q.eval m (pair a b) = p.eval m (pair b c) := by
  induction h with
  | lit => rfl
  | same hs => exact agree _ hs
  | other => rfl
  | one _ ih => simp only [Term.eval, ih]
  | two _ _ ih ih' => simp only [Term.eval, ih, ih']

/-- A fact that holds in each run holds of the second of two, as its copy. -/
theorem repeated_sound {shared} (m : Means) (Runs : Run → Prop) {p q : Term}
    (h : Copied shared p q) (each : ∀ a c, Runs a → p.eval m (pair a c) ≠ 0)
    (a b : Run) (hb : Runs b) (agree : ∀ n, shared n → a n = b n) :
    q.eval m (pair a b) ≠ 0 := by
  rw [copied_eval m h a b b agree]
  exact each b b hb

/-- In a goal about one run, a copy says what the fact does. -/
theorem alone_sound {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a : Run) (hp : p.eval m (pair a a) ≠ 0) : q.eval m (pair a a) ≠ 0 := by
  rw [copied_eval m h a a a (fun _ _ => rfl)]
  exact hp

/-- And there both runs are told the same. -/
theorem told_sound {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a : Run) : p.eval m (pair a a) = q.eval m (pair a a) :=
  (copied_eval m h a a a (fun _ _ => rfl)).symm

/-- `again` of another constant will not do: here constant 0 is never 0 in a
run, and constant 1 is. -/
theorem name_needed : ∃ (Runs : Run → Prop) (a b : Run), Runs a ∧ Runs b ∧
    (∀ r c, Runs r → (Term.name (.first 0)).eval ⟨fun _ x => x, fun _ x _ => x⟩ (pair r c) ≠ 0) ∧
    (Term.name (.again 1)).eval ⟨fun _ x => x, fun _ x _ => x⟩ (pair a b) = 0 :=
  ⟨fun r => r 0 = 1 ∧ r 1 = 0, fun n => 1 - n, fun n => 1 - n, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    fun r _ hr => by simp [Term.eval, pair, hr.1], rfl⟩

/-- Nor will a constant that the runs do not share and that stays as it is: in
each run constants 0 and 1 are equal, and across two runs they are not. -/
theorem share_needed : ∃ (m : Means) (Runs : Run → Prop) (a b : Run), Runs a ∧ Runs b ∧
    (∀ r c, Runs r →
      (Term.two 0 (.name (.first 0)) (.name (.first 1))).eval m (pair r c) ≠ 0) ∧
    (Term.two 0 (.name (.first 0)) (.name (.again 1))).eval m (pair a b) = 0 :=
  ⟨⟨fun _ x => x, fun _ x y => if x = y then 1 else 0⟩, fun r => r 0 = r 1,
    fun _ => 0, fun _ => 1, rfl, rfl,
    fun r _ hr => by simp [Term.eval, pair, hr], rfl⟩

/-- What a copy is made of speaks of the first run alone. -/
theorem copied_first {shared} (m : Means) {p q : Term} (h : Copied shared p q)
    (a b c : Run) : p.eval m (pair a b) = p.eval m (pair a c) := by
  induction h with
  | lit => rfl
  | same _ => rfl
  | other => rfl
  | one _ ih => simp only [Term.eval, ih]
  | two _ _ ih ih' => simp only [Term.eval, ih, ih']

/-- What the goal says of the runs: each part of `q` is a part of `p`, or says of
the second run what one does of the first. -/
def Echoed (shared : Nat → Prop) (p q : List Term) : Prop :=
  ∀ y ∈ q, ∃ x ∈ p, x = y ∨ Copied shared x y

/-- Run `a` reaches the call, where every part of `p` holds of it. -/
def Reaches (m : Means) (p : List Term) (a b : Run) : Prop :=
  ∀ x ∈ p, x.eval m (pair a b) ≠ 0

/-- Parts of the first run's path speak of it alone. -/
def Alone (p : List Term) : Prop :=
  ∀ m : Means, ∀ x ∈ p, ∀ a b c : Run, x.eval m (pair a b) = x.eval m (pair a c)

/-- Two runs that both reach the call are ones that the goal is about. -/
theorem echoed_holds {shared} (m : Means) {p q : List Term}
    (alone : Alone p) (h : Echoed shared p q) (a b : Run)
    (agree : ∀ n, shared n → a n = b n)
    (ra : Reaches m p a a) (rb : Reaches m p b b) :
    Reaches m p a b ∧ Reaches m q a b := by
  have pa : Reaches m p a b := fun x hx => by
    rw [alone m x hx a b a]; exact ra x hx
  refine ⟨pa, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl | hc⟩ := h y hy
  · exact pa x hx
  · rw [copied_eval m hc a b b agree]; exact rb x hx

/-- Where no two runs that both reach a call are told something else, what it
tells is the same in both. -/
theorem asks_sound {shared} (m : Means) (Runs : Run → Prop) {p q : List Term}
    (alone : Alone p) (h : Echoed shared p q) (told : List (Term × Term))
    (each : ∀ t ∈ told, Copied shared t.1 t.2)
    (goal : ∀ a b, Runs a → Runs b → (∀ n, shared n → a n = b n) →
      ¬ (Reaches m p a b ∧ Reaches m q a b ∧
        ∃ t ∈ told, t.1.eval m (pair a b) ≠ t.2.eval m (pair a b)))
    (a b : Run) (ha : Runs a) (hb : Runs b) (agree : ∀ n, shared n → a n = b n)
    (ra : Reaches m p a a) (rb : Reaches m p b b) :
    ∀ t ∈ told, t.1.eval m (pair a a) = t.1.eval m (pair b b) := by
  intro t ht
  apply Classical.byContradiction
  intro ne
  obtain ⟨h1, h2⟩ := echoed_holds m alone h a b agree ra rb
  apply goal a b ha hb agree
  refine ⟨h1, h2, t, ht, ?_⟩
  rw [copied_first m (each t ht) a b a, copied_eval m (each t ht) a b b agree]
  exact ne

/-- A yes or no that is never so in the first run and not in the second is the
same in both. -/
theorem turned_sound {shared} (m : Means) (Runs : Run → Prop) {p q : List Term}
    {s t : Term} (alone : Alone p) (h : Echoed shared p q) (hs : Copied shared s t)
    (goal : ∀ a b, Runs a → Runs b → (∀ n, shared n → a n = b n) →
      ¬ (Reaches m p a b ∧ Reaches m q a b ∧
        s.eval m (pair a b) ≠ 0 ∧ t.eval m (pair a b) = 0))
    (a b : Run) (ha : Runs a) (hb : Runs b) (agree : ∀ n, shared n → a n = b n)
    (ra : Reaches m p a a) (rb : Reaches m p b b) :
    s.eval m (pair a a) ≠ 0 ↔ s.eval m (pair b b) ≠ 0 := by
  have one : ∀ a b, Runs a → Runs b → (∀ n, shared n → a n = b n) →
      Reaches m p a a → Reaches m p b b →
      s.eval m (pair a a) ≠ 0 → s.eval m (pair b b) ≠ 0 := by
    intro a b ha hb agree ra rb sa sb
    obtain ⟨h1, h2⟩ := echoed_holds m alone h a b agree ra rb
    apply goal a b ha hb agree
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [copied_first m hs a b a]; exact sa
    · rw [copied_eval m hs a b b agree]; exact sb
  exact ⟨one a b ha hb agree ra rb,
    one b a hb ha (fun n hn => (agree n hn).symm) rb ra⟩

/-- A goal that leaves out a value holds where that value is told: here nothing
is asked of constant 0, which differs. -/
theorem all_needed : ∃ (m : Means) (a b : Run),
    ¬ (∃ t ∈ ([] : List (Term × Term)), t.1.eval m (pair a b) ≠ t.2.eval m (pair a b)) ∧
    (Term.name (.first 0)).eval m (pair a a) ≠ (Term.name (.first 0)).eval m (pair b b) :=
  ⟨⟨fun _ x => x, fun _ x _ => x⟩, fun _ => 0, fun _ => 1, by simp, by simp [Term.eval, pair]⟩

end Pia.Runs
