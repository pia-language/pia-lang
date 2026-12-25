import Statements

/-! The model of Pia.Theory.Assoc (#1405): a map is a list of entries
whose keys are never the same under `same`, newest first. `put` replaces
the value of the entry with the same key, or adds an entry; `del` filters
the key out. Each axiom holds for every type with an equivalence. -/

set_option linter.unusedSectionVars false

namespace AssocProofs

variable {k v : Type} (same : k → k → Bool)

/-- A key is stored once: no two entries' keys are the same. -/
def Distinct (l : List (k × v)) : Prop :=
  l.Pairwise (fun a b => same a.1 b.1 = false)

theorem filter_keeps {k v : Type} (p q : k × v → Bool) :
    ∀ l : List (k × v), (∀ a ∈ l, p a = true → q a = true) →
      (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | a :: t, h => by
    have ih := filter_keeps p q t (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hp : p a = true
    · have hq := h a (List.mem_cons_self ..) hp
      simp [List.filter, hq, List.find?, hp]
    · cases hq : q a <;> simp [List.filter, hq, List.find?, hp, ih]

section
variable {same}
variable (hr : ∀ a, same a a = true)
variable (hs : ∀ a b, same a b = true → same b a = true)
variable (ht : ∀ a b c, same a b = true → same b c = true → same a c = true)
include hs ht

theorem pred_eq {x z : k} (h : same x z = true) :
    (fun p : k × v => same p.1 x) = (fun p => same p.1 z) := by
  funext p
  cases h1 : same p.1 x <;> cases h2 : same p.1 z <;> try rfl
  · exact absurd (ht _ _ _ h2 (hs _ _ h)) (by simp [h1])
  · exact absurd (ht _ _ _ h1 h) (by simp [h2])

theorem filter_length (x : k) :
    ∀ l : List (k × v), Distinct same l →
      (l.filter (fun p => !same p.1 x)).length +
        (if l.any (fun p => same p.1 x) then 1 else 0) = l.length
  | [], _ => rfl
  | a :: t, hd => by
    rw [Distinct, List.pairwise_cons] at hd
    have ih := filter_length x t hd.2
    by_cases ha : same a.1 x = true
    · have hall : ∀ b ∈ t, same b.1 x = false := by
        intro b hb
        cases hbx : same b.1 x
        · rfl
        · have := hd.1 b hb
          rw [ht _ _ _ ha (hs _ _ hbx)] at this
          exact absurd this (by simp)
      have hf : t.filter (fun p => !same p.1 x) = t :=
        List.filter_eq_self.mpr (fun b hb => by simp [hall b hb])
      have hany : t.any (fun p => same p.1 x) = false := by
        simp only [List.any_eq_false]; intro b hb; simp [hall b hb]
      simp [List.filter, ha, hf, hany]
    · simp only [Bool.not_eq_true] at ha
      have hany : (a :: t).any (fun p => same p.1 x) =
          t.any (fun p => same p.1 x) := by simp [ha]
      have hf : (a :: t).filter (fun p => !same p.1 x) =
          a :: t.filter (fun p => !same p.1 x) := by simp [ha]
      rw [hany, hf, List.length_cons, List.length_cons]
      omega
end

/-- Replaces the value of the entry whose key is the same as `x`. -/
def setv (x : k) (y : v) (p : k × v) : k × v :=
  if same p.1 x then (p.1, y) else p

theorem setv_key (x : k) (y : v) (p : k × v) : (setv same x y p).1 = p.1 := by
  unfold setv; split <;> rfl

theorem any_map_setv (x z : k) (y : v) (l : List (k × v)) :
    (l.map (setv same x y)).any (fun p => same p.1 z) = l.any (fun p => same p.1 z) := by
  simp [List.any_map, Function.comp_def, setv_key]

theorem find_map_setv (x z : k) (y : v) (l : List (k × v)) :
    (l.map (setv same x y)).find? (fun p => same p.1 z) =
      (l.find? (fun p => same p.1 z)).map (setv same x y) := by
  simp [List.find?_map, Function.comp_def, setv_key]

theorem any_of_find {p : k × v → Bool} {l : List (k × v)} {q : k × v}
    (h : l.find? p = some q) : l.any p = true :=
  List.any_eq_true.mpr ⟨q, List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem find_of_any {p : k × v → Bool} {l : List (k × v)} (h : l.any p = true) :
    l.find? p ≠ none := by
  intro hf
  rw [List.find?_eq_none] at hf
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  exact hf a ha hp

/-- Lookups on the entry list. -/
def getl [Inhabited v] (l : List (k × v)) (z : k) : v :=
  ((l.find? (fun p => same p.1 z)).map Prod.snd).getD default

def keyl (l : List (k × v)) (z : k) : k :=
  ((l.find? (fun p => same p.1 z)).map Prod.fst).getD z

def putl (l : List (k × v)) (x : k) (y : v) : List (k × v) :=
  if l.any (fun p => same p.1 x) then l.map (setv same x y) else (x, y) :: l

section
variable {same}
variable (hr : ∀ a, same a a = true)
variable (hs : ∀ a b, same a b = true → same b a = true)
variable (ht : ∀ a b c, same a b = true → same b c = true → same a c = true)
include hs ht

theorem find_same {l : List (k × v)} {z : k} {p : k × v}
    (hf : l.find? (fun q => same q.1 z) = some p) : same p.1 z = true := by
  simpa using List.find?_some hf

theorem putl_distinct (l : List (k × v)) (x : k) (y : v) (hd : Distinct same l) :
    Distinct same (putl same l x y) := by
  unfold putl
  split
  · unfold Distinct; rw [List.pairwise_map]
    exact hd.imp (fun hab => by simpa [setv_key] using hab)
  · next h =>
    unfold Distinct; rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hd⟩
    cases hxb : same x b.1
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨b, hb, hs _ _ hxb⟩) h

theorem putl_has (l : List (k × v)) (x : k) (y : v) (z : k) :
    (putl same l x y).any (fun p => same p.1 z) =
      (same x z || l.any (fun p => same p.1 z)) := by
  unfold putl
  split
  · next h =>
    rw [any_map_setv]
    by_cases hxz : same x z = true
    · rw [pred_eq hs ht hxz] at h; simp [h, hxz]
    · simp [hxz]
  · simp

theorem putl_get [Inhabited v] (l : List (k × v)) (x : k) (y : v) (z : k) :
    getl same (putl same l x y) z = if same x z = true then y else getl same l z := by
  unfold putl getl
  split
  · next h =>
    rw [find_map_setv]
    by_cases hxz : same x z = true
    · rw [pred_eq hs ht hxz] at h
      cases hf : l.find? (fun p => same p.1 z) with
      | none => exact absurd hf (find_of_any h)
      | some p =>
        have hpx : same p.1 x = true := ht _ _ _ (find_same hs ht hf) (hs _ _ hxz)
        simp [hxz, setv, hpx]
    · cases hf : l.find? (fun p => same p.1 z) with
      | none => simp [hxz]
      | some p =>
        have hpx : same p.1 x = false := by
          cases e : same p.1 x
          · rfl
          · exact absurd (ht _ _ _ (hs _ _ e) (find_same hs ht hf)) hxz
        simp [hxz, setv, hpx]
  · by_cases hxz : same x z = true <;> simp [hxz]

theorem putl_key (l : List (k × v)) (x : k) (y : v) (z : k) :
    keyl same (putl same l x y) z =
      if same x z = true then
        (if l.any (fun p => same p.1 x) = true then keyl same l x else x)
      else keyl same l z := by
  unfold putl keyl
  split
  · next h =>
    rw [find_map_setv]
    by_cases hxz : same x z = true
    · rw [pred_eq hs ht hxz]
      have hz := h
      rw [pred_eq hs ht hxz] at hz
      cases hf : l.find? (fun p => same p.1 z) with
      | none => exact absurd hf (find_of_any hz)
      | some p => simp [hxz, setv_key]
    · cases hf : l.find? (fun p => same p.1 z) with
      | none => simp [hxz]
      | some p => simp [hxz, setv_key]
  · next h =>
    by_cases hxz : same x z = true <;> simp [hxz]

theorem putl_length (l : List (k × v)) (x : k) (y : v) :
    ((putl same l x y).length : Int) =
      if l.any (fun p => same p.1 x) = true then (l.length : Int) else l.length + 1 := by
  unfold putl
  split <;> simp_all

theorem del_any (l : List (k × v)) (x z : k) :
    (l.filter (fun p => !same p.1 x)).any (fun p => same p.1 z) =
      (decide (same x z = false) && l.any (fun p => same p.1 z)) := by
  by_cases hxz : same x z = true
  · have : decide (same x z = false) = false := by simp [hxz]
    rw [this, Bool.false_and, List.any_eq_false]
    intro a ha hz
    have hax : same a.1 x = true := ht _ _ _ (by simpa using hz) (hs _ _ hxz)
    have := (List.mem_filter.mp ha).2
    simp [hax] at this
  · have : decide (same x z = false) = true := by simpa using hxz
    rw [this, Bool.true_and]
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases hax : same a.1 x = true
      · have haz : same a.1 z = false := by
          cases e : same a.1 z
          · rfl
          · exact absurd (ht _ _ _ (hs _ _ hax) e) hxz
        simp [hax, haz, ih]
      · simp [hax, ih]

theorem del_find (l : List (k × v)) (x z : k) (h : same x z = false) :
    (l.filter (fun p => !same p.1 x)).find? (fun p => same p.1 z) =
      l.find? (fun p => same p.1 z) := by
  apply filter_keeps
  intro a _ ha
  cases e : same a.1 x
  · rfl
  · exact absurd (ht _ _ _ (hs _ _ e) ha) (by simp [h])
end

/-- The model: entries whose keys are never the same, newest first. -/
def model (_hr : ∀ a, same a a = true)
    (hs : ∀ a b, same a b = true → same b a = true)
    (ht : ∀ a b c, same a b = true → same b c = true → same a c = true)
    [Inhabited v] : Pia.Theory.Assoc.Assoc k same v where
  map := { l : List (k × v) // Distinct same l }
  empty := ⟨[], List.Pairwise.nil⟩
  has m z := m.1.any (fun p => same p.1 z)
  get m z := getl same m.1 z
  key m z := keyl same m.1 z
  size m := m.1.length
  put m x y := ⟨putl same m.1 x y, putl_distinct hs ht m.1 x y m.2⟩
  del m x := ⟨m.1.filter (fun p => !same p.1 x), m.2.sublist (List.filter_sublist)⟩
  empty_has _ := rfl
  empty_size := rfl
  size_low _ := by omega
  class_has m x z h := by show _ = _; rw [pred_eq hs ht h]
  class_get m x z h := by show getl _ _ _ = getl _ _ _; unfold getl; rw [pred_eq hs ht h]
  class_key m x z h := by
    show keyl _ _ _ = keyl _ _ _
    have hx : m.1.any (fun p => same p.1 z) = true := by
      rw [← pred_eq hs ht h.1]; exact h.2
    unfold keyl
    rw [pred_eq hs ht h.1]
    cases hf : List.find? (fun p => same p.fst z) m.val with
    | none => exact absurd hf (find_of_any hx)
    | some p => rfl
  key_same m x h := by
    show same (keyl _ _ _) _ = true
    unfold keyl
    cases hf : List.find? (fun p => same p.fst x) m.val with
    | none => exact absurd hf (find_of_any h)
    | some p => simpa using find_same hs ht hf
  put_has m x y z := putl_has hs ht m.1 x y z
  put_get m x y z := by
    show getl _ _ _ = _
    rw [putl_get hs ht]; rfl
  put_key m x y z := by
    show keyl _ _ _ = _
    rw [putl_key hs ht]; rfl
  put_size m x y := by
    show ((putl same m.1 x y).length : Int) = _
    rw [putl_length hs ht]; rfl
  del_has m x z := del_any hs ht m.1 x z
  del_get m x z h := by
    constructor
    · show getl _ _ _ = getl _ _ _; unfold getl; rw [del_find hs ht _ _ _ h]
    · show keyl _ _ _ = keyl _ _ _; unfold keyl; rw [del_find hs ht _ _ _ h]
  del_size m x := by
    have hl := filter_length hs ht x m.1 m.2
    show ((m.1.filter _).length : Int) = _
    by_cases h : m.1.any (fun p => same p.1 x) = true
    · rw [dite_eq_left_of_eq_true (eq_true h)]; simp only [h, ite_true] at hl
      show _ = ((m.1.length : Int)) - 1; omega
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have h' : m.1.any (fun p => same p.1 x) = false := by simpa using h
      rw [h'] at hl
      show _ = ((m.1.length : Int)); simp only [Bool.false_eq_true, ite_false] at hl; omega

theorem lists : Pia.Theory.Assoc.lists := by
  intro k same v _ _ hr hs ht
  exact ⟨model same hr hs ht, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end AssocProofs
