import Statements

/-! The models of Pia.Mem.Blocks (ADR 0100): a heap is the set of live
blocks, `Int → Bool`, so there is no bound on how many blocks a heap
has. `take` adds a block, `give` removes it, and each axiom holds by
cases on whether the block asked about is the one changed. A list of
given-back blocks (#1300) is a `List Int` with no block twice: `push`
puts a block that is not on it in front, and `rest` is the tail. -/

namespace BlocksProofs

theorem sets : Pia.Mem.Blocks.sets :=
  ⟨{ heap := Int → Bool,
     none := fun _ => false,
     live := fun h b => h b,
     take := fun h b => fun c => decide (c = b) || h c,
     give := fun h b => fun c => decide (c ≠ b) && h c,
     none_live := fun _ _ => rfl,
     take_live := fun _ _ _ _ => rfl,
     give_live := fun _ _ _ _ => rfl },
   rfl, HEq.rfl, HEq.rfl⟩

/-- Block numbers, none twice. -/
abbrev Once := {l : List Int // l.Nodup ∧ ∀ b ∈ l, 0 ≤ b}

def push (l : Once) (b : Int) : Once :=
  if h : b ∉ l.1 ∧ 0 ≤ b then
    ⟨b :: l.1, List.nodup_cons.mpr ⟨h.1, l.2.1⟩, by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.2
      · exact l.2.2 c hc⟩
  else l

def first (l : Once) : Int := match l.1 with | [] => 0 | b :: _ => b + 1

def rest (l : Once) : Once :=
  ⟨l.1.tail, l.2.1.sublist (List.tail_sublist _),
   fun b hb => l.2.2 b (List.mem_of_mem_tail hb)⟩

def has (l : Once) (b : Int) : Bool := decide (b ∈ l.1)

def linked (v : Int) : Once :=
  if h : 1 ≤ v then ⟨[v - 1], by simp, by simp; omega⟩ else ⟨[], by simp, by simp⟩

theorem push_of (l : Once) (b : Int) (h0 : 0 ≤ b) (h : has l b = false) :
    (push l b).1 = b :: l.1 := by
  have h' : b ∉ l.1 := by simpa [has] using h
  simp [push, h', h0]

theorem push_has (l : Once) (b c : Int) (h0 : 0 ≤ b) :
    has (push l b) c = (decide (c = b) || has l c) := by
  by_cases h : b ∈ l.1
  · have hp : push l b = l := by simp [push, h]
    rw [hp]
    by_cases hc : c = b
    · subst hc; simp [has, h]
    · simp [hc]
  · have hp := push_of l b h0 (by simp [has, h])
    simp [has, hp]

theorem rest_has (l : Once) (b : Int) :
    has (rest l) b = (has l b && decide (first l ≠ b + 1)) := by
  obtain ⟨l, hn, hp⟩ := l
  cases l with
  | nil => simp [has, rest]
  | cons a t =>
    have ha : a ∉ t := (List.nodup_cons.mp hn).1
    by_cases hb : b = a
    · subst hb; simp [has, rest, first, ha]
    · have h1 : ¬ a + 1 = b + 1 := by omega
      by_cases ht : b ∈ t <;> simp [has, rest, first, hb, h1, ht]

theorem first_has (l : Once) (b : Int) (h0 : 0 ≤ b) (h : first l = b + 1) : has l b = true := by
  obtain ⟨l, hn, hp⟩ := l
  cases l with
  | nil => simp only [first] at h; omega
  | cons a t =>
    simp only [first] at h
    have : b = a := by omega
    simp [has, this]

theorem ended (l : Once) (b : Int) (h : first l = 0) : has l b = false := by
  obtain ⟨l, hn, hp⟩ := l
  cases l with
  | nil => simp [has]
  | cons a t =>
    have := hp a (by simp)
    simp only [first] at h
    omega

theorem once : Pia.Mem.Blocks.once :=
  ⟨{ list := Once,
     none := ⟨[], by simp, by simp⟩,
     push := push,
     first := first,
     rest := rest,
     has := has,
     linked := linked,
     none_has := fun _ _ => by simp [has],
     none_first := rfl,
     push_first := fun l b h => by simp [first, push_of l b h.1.1 h.2],
     push_rest := fun l b h => by
       apply Subtype.ext
       simp [rest, push_of l b h.1.1 h.2],
     push_has := fun l b c h => push_has l b c h.1.1,
     rest_has := fun l b _ => rest_has l b,
     first_has := fun l b h => first_has l b h.1.1 h.2,
     ended := fun l b h => ended l b h.2,
     linked_first := fun v h => by
       unfold linked
       split
       · simp [first]
       · simp only [first]; omega },
   rfl, HEq.rfl, HEq.rfl⟩

end BlocksProofs
