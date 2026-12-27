/-
What a value of a recursive type is (ADR 0047; ADR 0122, amendment 1). piac
proves that a recursion on such a value ends from facts about how deep and how
large the value is and each that it holds, since a solver does not find them.
A core file states them once for each type, over a constant for the value
(`runRecursive` in src/verify/Encoder.cpp), and tools/pia-check/Meaning.pia
holds each one that a goal assumes to that. This file proves them of trees:

1. `least_sound`: a value's depth is at least 0, and its size at least 1.
2. `smaller_sound`: each value that a value holds, on its own or in a buffer,
   is less deep and smaller. `element_sound` says it as piac does of a buffer:
   of each index that is within its length.
3. `other_sound`: a value that another constructor made can be read as one
   whose buffers have no elements, so what is said of a buffer's elements needs
   no word of the constructor.
4. `guard_needed`: nothing is smaller than a value that holds none, so what is
   said of a value held on its own does need it.
5. `handle_sound`: there is a handle for each buffer that gives the buffer back.

What it takes as given: that a value is built before the one that holds it, so
that it is a tree, and that the numbers in it are in their types' ranges, as
they were when it was built.
-/
namespace Pia.Recursive

/-- A value: which constructor made it, and the values that it holds. -/
inductive Value where
  | made (tag : Nat) (held : List Value)

def Value.held : Value → List Value
  | .made _ vs => vs

mutual
def depth : Value → Nat
  | .made _ vs => deepest vs
/-- One more than the deepest of them, or 0 for none. -/
def deepest : List Value → Nat
  | [] => 0
  | v :: vs => max (depth v + 1) (deepest vs)
end

mutual
def size : Value → Nat
  | .made _ vs => 1 + total vs
def total : List Value → Nat
  | [] => 0
  | v :: vs => size v + total vs
end

theorem least_sound (v : Value) : 0 ≤ depth v ∧ 1 ≤ size v := by
  cases v
  rw [size]
  omega

theorem depth_lt : ∀ (vs : List Value) (p : Value), p ∈ vs → depth p < deepest vs
  | v :: vs, p, h => by
    rw [deepest]
    cases h with
    | head => omega
    | tail _ h => have := depth_lt vs p h; omega

theorem size_le : ∀ (vs : List Value) (p : Value), p ∈ vs → size p ≤ total vs
  | v :: vs, p, h => by
    rw [total]
    cases h with
    | head => omega
    | tail _ h => have := size_le vs p h; omega

theorem smaller_sound (v p : Value) (h : p ∈ v.held) : depth p < depth v ∧ size p < size v := by
  cases v with
  | made t vs =>
    have hd := depth_lt vs p h
    have hs := size_le vs p h
    rw [depth, size]
    omega

/-- A buffer that a value holds: its length, and what is at each index, which
is any value at all where the index is not less than that. -/
structure Buffer where
  len : Nat
  at_ : Nat → Value

/-- v holds each element of b. -/
def Holds (v : Value) (b : Buffer) : Prop := ∀ i, i < b.len → b.at_ i ∈ v.held

theorem element_sound (v : Value) (b : Buffer) (h : Holds v b) (i : Nat) (hi : i < b.len) :
    depth (b.at_ i) < depth v ∧ size (b.at_ i) < size v :=
  smaller_sound v _ (h i hi)

/-- What a value that another constructor made has in the place of a buffer. -/
theorem other_sound (v : Value) : ∃ b : Buffer, Holds v b :=
  ⟨⟨0, fun _ => v⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem guard_needed : ∃ v : Value, ∀ p : Value, ¬ size p < size v := by
  refine ⟨.made 0 [], fun p => ?_⟩
  have := (least_sound p).2
  rw [size, total]
  omega

theorem handle_sound (α : Type) : ∃ (H : Type) (of : α → H) (at_ : H → α), ∀ a, at_ (of a) = a :=
  ⟨α, id, id, fun _ => rfl⟩

end Pia.Recursive
