/-
When an instance is a copy of its generic's proof (tools/pia-check/Copies.pia,
ADR 0122).

A generic is proved once, over types of which nothing is known: its goals hold
whatever type is put for each (`Proved`). The checker compares an instance with
that proof. The operations are the same, and each type is the proof's own, or the
proof's with one put for the type in it that the proof knows nothing of, the same
one each time (`Fits`).

`one_put` is that the types are then the proof's with one type put for each, so
the instance is the generic's code at those and `copy_sound` holds: what is
proved at every type holds of it. `one_needed` is that where two are put for one
the instance may do what the proof has shown that no code does, and
`inside_needed` that this is so where one of the two is the type of the elements
of a slice, which comparing whole types does not find. `known_needed` is the same
of a type that the proof does know.

`again_sound` is that a function made again for one that calls it gives what the
other does: both have the same code (`shape`), and what each calls in the same
place is one function, or two of which that is so in turn, which may be the two
themselves.

That a contract means the same at an instance also needs what it calls to promise
what the proof took from it, which is `instance_ok` in Contract.lean.
-/
namespace Pia.Copies

/-- A type, as the core file writes it: one that the proof knows, one that it
knows nothing of, or a slice of one. -/
inductive Ty
  | known (n : Nat)
  | unknown (h : Nat)
  | slice (t : Ty)
deriving DecidableEq

/-- The type with those put for the ones that the proof knows nothing of. -/
def Ty.put (s : Nat → Ty) : Ty → Ty
  | .known n => .known n
  | .unknown h => s h
  | .slice t => .slice (t.put s)

/-- The one in it that the proof knows nothing of. -/
def Ty.hole : Ty → Option Nat
  | .known _ => none
  | .unknown h => some h
  | .slice t => t.hole

theorem put_same (s s' : Nat → Ty) (t : Ty) (h : ∀ n, t.hole = some n → s n = s' n) :
    t.put s = t.put s' := by
  induction t with
  | known n => rfl
  | unknown n => exact h n rfl
  | slice t ih => simp only [Ty.put]; rw [ih h]

/-- The n types `us` are put for `ts`, by the checker's comparison: each is its
own with x put for the type in it, and two in which that is the same have the same
x. Where there is none in it, it is itself. -/
def Fits (n : Nat) (ts us : Nat → Ty) : Prop :=
  ∃ x : Nat → Ty, (∀ i, i < n → us i = (ts i).put (fun _ => x i)) ∧
    ∀ i j h, i < n → j < n → (ts i).hole = some h → (ts j).hole = some h → x i = x j

theorem one_put (n : Nat) (ts us : Nat → Ty) (h : Fits n ts us) :
    ∃ s, ∀ i, i < n → us i = (ts i).put s := by
  classical
  obtain ⟨x, hx, one⟩ := h
  refine ⟨fun h => if e : ∃ i, i < n ∧ (ts i).hole = some h then x e.choose else .unknown h, ?_⟩
  intro i hi
  rw [hx i hi]
  apply put_same
  intro h hh
  have e : ∃ j, j < n ∧ (ts j).hole = some h := ⟨i, hi, hh⟩
  simp only [e, dite_true]
  exact one i _ h hi e.choose_spec.1 hh e.choose_spec.2

/-- The goals of the code hold at every type put for those it knows nothing of.
`goals` says what they are for code with values of those types. -/
def Proved (goals : (Nat → Ty) → Prop) (ts : Nat → Ty) : Prop :=
  ∀ s, goals (fun i => (ts i).put s)

/-- What code does depends on the types of its own n values only. -/
def Local (n : Nat) (goals : (Nat → Ty) → Prop) : Prop :=
  ∀ ts us, (∀ i, i < n → ts i = us i) → goals ts → goals us

theorem copy_sound (n : Nat) (goals : (Nat → Ty) → Prop) (ts us : Nat → Ty)
    (hl : Local n goals) (hp : Proved goals ts) (h : Fits n ts us) : goals us := by
  obtain ⟨s, hu⟩ := one_put n ts us h
  exact hl _ _ (fun i hi => (hu i hi).symm) (hp s)

/-- Each of the types is the proof's with some type put for the one in it. -/
def Each (n : Nat) (ts us : Nat → Ty) : Prop :=
  ∀ i, i < n → ∃ x, us i = (ts i).put (fun _ => x)

/-- Two values of one type that the proof knows nothing of, at two types. -/
theorem one_needed : ∃ (goals : (Nat → Ty) → Prop) (ts us : Nat → Ty),
    Local 2 goals ∧ Proved goals ts ∧ Each 2 ts us ∧ ¬ goals us :=
  ⟨fun ts => ts 0 = ts 1, fun _ => .unknown 0, .known,
    fun _ _ h g => (h 0 (by decide)).symm.trans (Eq.trans g (h 1 (by decide))),
    fun _ => rfl, fun i _ => ⟨.known i, rfl⟩, by simp⟩

/-- A slice of that type and a value of it, at two types. Where whole types are
the same, so are those put for them. -/
theorem inside_needed : ∃ (goals : (Nat → Ty) → Prop) (ts us : Nat → Ty),
    Local 2 goals ∧ Proved goals ts ∧ Each 2 ts us ∧
    (∀ i j, i < 2 → j < 2 → ts i = ts j → us i = us j) ∧ ¬ goals us := by
  refine ⟨fun ts => ts 0 = .slice (ts 1),
    fun i => if i = 0 then .slice (.unknown 0) else .unknown 0,
    fun i => if i = 0 then .slice (.known 0) else .known 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h g
    simpa [← h 0 (by decide), ← h 1 (by decide)] using g
  · intro s; rfl
  · intro i _
    by_cases h : i = 0
    · exact ⟨.known 0, by simp [h, Ty.put]⟩
    · exact ⟨.known 1, by simp [h, Ty.put]⟩
  · intro i j _ _ h
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] at h ⊢
  · simp

/-- Another type for one that the proof knows. -/
theorem known_needed : ∃ (goals : (Nat → Ty) → Prop) (ts us : Nat → Ty),
    Local 1 goals ∧ Proved goals ts ∧ ¬ goals us :=
  ⟨fun ts => ts 0 = .known 0, fun _ => .known 0, fun _ => .known 1,
    fun _ _ h g => (h 0 (by decide)).symm.trans g, fun _ => rfl, by simp⟩

/-- What function f gives where calls are n deep at most: `shape f` says it from
what each call in its code gives, and `callee f i` is what the i-th one calls. -/
def run {U : Type} (shape : Nat → (Nat → U → U) → U → U) (callee : Nat → Nat → Nat)
    (none : U → U) : Nat → Nat → U → U
  | 0, _ => none
  | n + 1, f => shape f (fun i => run shape callee none n (callee f i))

/-- `again` and `matched` (tools/pia-check/Copies.pia), with R the pairs of
functions that they compare. -/
theorem again_sound {U : Type} (shape : Nat → (Nat → U → U) → U → U) (callee : Nat → Nat → Nat)
    (none : U → U) (R : Nat → Nat → Prop) (same : ∀ f d, R f d → shape f = shape d)
    (goes : ∀ f d i, R f d → callee f i = callee d i ∨ R (callee f i) (callee d i)) :
    ∀ n f d, R f d → run shape callee none n f = run shape callee none n d := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro f d h
    simp only [run]
    rw [same f d h]
    congr 1
    funext i
    rcases goes f d i h with e | r
    · rw [e]
    · exact ih _ _ r

/-- `any_value` (tools/pia-check/Copies.pia): what is proved with any value of a
type in one place holds with the one that an instance has there. -/
theorem any_value_sound {V : Type} (goal : V → Prop) (proved : ∀ v, goal v) (c : V) : goal c :=
  proved c

/-- What a call may leave of the memory `m`: other values at the operands it
writes, and the same at the rest. -/
def Left {V : Type} (writes : Nat → Prop) (m m' : Nat → V) : Prop :=
  ∀ i, ¬ writes i → m' i = m i

/-- `no_more` for what a call writes: what is proved of all that the proof's call
may leave holds of what one that writes less leaves. -/
theorem less_sound {V : Type} (may does : Nat → Prop) (less : ∀ i, does i → may i)
    (goal : (Nat → V) → Prop) (m : Nat → V) (proved : ∀ m', Left may m m' → goal m') :
    ∀ m', Left does m m' → goal m' :=
  fun m' h => proved m' (fun i no => h i (fun d => no (less i d)))

/-- One that writes more may leave what the proof knows nothing of. -/
theorem less_needed : ∃ (may does : Nat → Prop) (goal : (Nat → Nat) → Prop) (m : Nat → Nat),
    (∀ m', Left may m m' → goal m') ∧ ¬ ∀ m', Left does m m' → goal m' :=
  ⟨fun _ => False, fun _ => True, fun m' => m' 0 = 0, fun _ => 0,
    fun _ h => h 0 (fun f => f), fun h => by
      have := h (fun _ => 1) (fun _ no => absurd trivial no)
      simp at this⟩

end Pia.Copies
