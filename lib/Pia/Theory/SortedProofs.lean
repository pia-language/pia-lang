import Statements

/-! The model of Pia.Theory.Sorted (#1405): a map is a list of entries
sorted by `less`, so no two keys are equivalent (neither less than the
other). `put` inserts in order, or replaces the value of the equivalent
key and keeps the stored key; `del` filters the key out. `below` counts
the entries less than a key and `nth` reads an index. Each axiom holds for
every type with a strict weak order, by induction on the list. -/

set_option linter.unusedSectionVars false
-- if_pos and if_neg read best here; Lean 4.36 deprecates them for longer names.
set_option linter.deprecated false

namespace SortedProofs

section
variable {k v : Type} (less : k → k → Bool)

/-- Two keys are one key when neither is less than the other. -/
def eqv (a b : k) : Bool := !less a b && !less b a

def ins (x : k) (y : v) : List (k × v) → List (k × v)
  | [] => [(x, y)]
  | p :: t =>
    if less x p.1 then (x, y) :: p :: t
    else if less p.1 x then p :: ins x y t
    else (p.1, y) :: t

def hasl (l : List (k × v)) (z : k) : Bool := l.any (fun p => eqv less p.1 z)

def getl [Inhabited v] (l : List (k × v)) (z : k) : v :=
  ((l.find? (fun p => eqv less p.1 z)).map Prod.snd).getD default

def keyl (l : List (k × v)) (z : k) : k :=
  ((l.find? (fun p => eqv less p.1 z)).map Prod.fst).getD z

def cnt (l : List (k × v)) (z : k) : Nat := (l.filter (fun p => less p.1 z)).length

def apart (x : k) (p : k × v) : Bool := less x p.1 || less p.1 x

abbrev Srt (l : List (k × v)) : Prop := l.Pairwise (fun a b => less a.1 b.1 = true)

variable {less}
variable (hasym : ∀ a b : k, less a b = true → less b a = false)
variable (hirr : ∀ a : k, less a a = false)
variable (htr : ∀ a b c : k, less a b = true → less b c = true → less a c = true)
variable (hinc : ∀ a b c : k, less a b = false → less b a = false → less b c = false →
  less c b = false → less a c = false ∧ less c a = false)
include hasym hirr htr hinc

theorem eqv_refl (a : k) : eqv less a a = true := by simp [eqv, hirr]

theorem eqv_symm (a b : k) : eqv less a b = eqv less b a := by
  simp [eqv, Bool.and_comm]

theorem eqv_trans {a b c : k} (h1 : eqv less a b = true) (h2 : eqv less b c = true) :
    eqv less a c = true := by
  simp [eqv] at h1 h2 ⊢
  exact hinc a b c h1.1 h1.2 h2.1 h2.2

/-- less p _ respects eqv on its right. -/
theorem less_right {p x z : k} (h : eqv less x z = true) : less p x = less p z := by
  simp [eqv] at h
  cases e1 : less p x <;> cases e2 : less p z <;> try rfl
  · -- less p z, not less p x
    cases e3 : less x p
    · exact absurd (hinc z x p h.2 h.1 e3 e1).2 (by simp [e2])
    · exact absurd (htr x p z e3 e2) (by simp [h.1])
  · cases e3 : less z p
    · exact absurd (hinc x z p h.1 h.2 e3 e2).2 (by simp [e1])
    · exact absurd (htr z p x e3 e1) (by simp [h.2])

/-- less _ p respects eqv on its left. -/
theorem less_left {p x z : k} (h : eqv less x z = true) : less x p = less z p := by
  simp [eqv] at h
  cases e1 : less x p <;> cases e2 : less z p <;> try rfl
  · cases e3 : less p x
    · exact absurd (hinc p x z e3 e1 h.1 h.2).2 (by simp [e2])
    · exact absurd (htr z p x e2 e3) (by simp [h.2])
  · cases e3 : less p z
    · exact absurd (hinc p z x e3 e2 h.2 h.1).2 (by simp [e1])
    · exact absurd (htr x p z e1 e3) (by simp [h.1])

theorem eqv_left {a b : k} (z : k) (h : eqv less a b = true) :
    eqv less a z = eqv less b z := by
  cases e1 : eqv less a z <;> cases e2 : eqv less b z <;> try rfl
  · exact absurd (eqv_trans hasym hirr htr hinc h e2) (by simp [e1])
  · exact absurd (eqv_trans hasym hirr htr hinc
      (by rw [eqv_symm hasym hirr htr hinc]; exact h) e1) (by simp [e2])

theorem pred_eqv {x z : k} (h : eqv less x z = true) :
    (fun p : k × v => eqv less p.1 x) = (fun p => eqv less p.1 z) := by
  funext p
  cases e1 : eqv less p.1 x <;> cases e2 : eqv less p.1 z <;> try rfl
  · exact absurd (eqv_trans hasym hirr htr hinc e2 (by rw [eqv_symm hasym hirr htr hinc]; exact h))
      (by simp [e1])
  · exact absurd (eqv_trans hasym hirr htr hinc e1 h) (by simp [e2])

theorem pred_less {x z : k} (h : eqv less x z = true) :
    (fun p : k × v => less p.1 x) = (fun p => less p.1 z) := by
  funext p; exact less_right hasym hirr htr hinc h

theorem less_not_eqv {a b : k} (h : less a b = true) : eqv less a b = false := by
  simp [eqv, h]

/-- Every key after the head of a sorted list is greater than it. -/
theorem head_less {p : k × v} {t : List (k × v)} (hs : Srt less (p :: t)) {r : k × v}
    (hr : r ∈ t) : less p.1 r.1 = true := (List.pairwise_cons.mp hs).1 r hr

/-- Nothing in a sorted tail is eqv to a key at or below its head. -/
theorem tail_apart {p : k × v} {t : List (k × v)} (hs : Srt less (p :: t)) {x : k}
    (hx : less x p.1 = true ∨ eqv less p.1 x = true) : hasl less t x = false := by
  simp only [hasl, List.any_eq_false]
  intro r hr he
  have hpr := head_less hasym hirr htr hinc hs hr
  rcases hx with hx | hx
  · have := htr _ _ _ hx hpr
    rw [less_right hasym hirr htr hinc he, hirr] at this
    exact absurd this (by simp)
  · have he' : eqv less p.1 r.1 = true :=
      eqv_trans hasym hirr htr hinc hx (by rw [eqv_symm hasym hirr htr hinc]; exact he)
    rw [less_not_eqv hasym hirr htr hinc hpr] at he'
    exact absurd he' (by simp)

theorem ins_keys (x : k) (y : v) : ∀ (l : List (k × v)) (q : k × v), q ∈ ins less x y l →
    q.1 = x ∨ ∃ r ∈ l, r.1 = q.1
  | [], q, hq => by simp [ins] at hq; simp [hq]
  | p :: t, q, hq => by
    unfold ins at hq
    split at hq
    · simp at hq
      rcases hq with hq | hq | hq
      · simp [hq]
      · exact Or.inr ⟨p, by simp, by rw [hq]⟩
      · exact Or.inr ⟨q, by simp [hq], rfl⟩
    · split at hq
      · simp at hq
        rcases hq with hq | hq
        · exact Or.inr ⟨p, by simp, by rw [hq]⟩
        · rcases ins_keys x y t q hq with h | ⟨r, hr, e⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, by simp [hr], e⟩
      · simp at hq
        rcases hq with hq | hq
        · exact Or.inr ⟨p, by simp, by rw [hq]⟩
        · exact Or.inr ⟨q, by simp [hq], rfl⟩

theorem ins_sorted (x : k) (y : v) : ∀ l : List (k × v), Srt less l → Srt less (ins less x y l)
  | [], _ => by simp [ins]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    unfold ins
    split
    · next hxp =>
      refine List.Pairwise.cons ?_ hs
      intro r hr
      simp at hr
      rcases hr with hr | hr
      · rw [hr]; exact hxp
      · exact htr _ _ _ hxp (head_less hasym hirr htr hinc hs hr)
    · split
      · next _ hpx =>
        refine List.Pairwise.cons ?_ (ins_sorted x y t ht)
        intro q hq
        rcases ins_keys hasym hirr htr hinc x y t q hq with e | ⟨r, hr, e⟩
        · rw [e]; exact hpx
        · rw [← e]; exact head_less hasym hirr htr hinc hs hr
      · refine List.Pairwise.cons ?_ ht
        intro r hr
        exact head_less hasym hirr htr hinc hs hr

theorem ins_has (x : k) (y : v) (z : k) : ∀ l : List (k × v),
    hasl less (ins less x y l) z = (eqv less x z || hasl less l z)
  | [] => by simp [ins, hasl]
  | p :: t => by
    have ih := ins_has x y z t
    simp only [hasl] at ih ⊢
    unfold ins
    split
    · simp [List.any_cons]
    · split
      · simp only [List.any_cons, ih]
        cases eqv less x z <;> cases eqv less p.1 z <;> simp
      · next h1 h2 =>
        have hpx : eqv less p.1 x = true := by simp [eqv, h1, h2]
        have e := eqv_left hasym hirr htr hinc z hpx
        simp only [List.any_cons, e]
        cases eqv less x z <;> simp

theorem ins_find (x : k) (y : v) (z : k) : ∀ l : List (k × v), Srt less l →
    (ins less x y l).find? (fun p => eqv less p.1 z) =
      if eqv less x z then some ((if hasl less l x then keyl less l x else x), y)
      else l.find? (fun p => eqv less p.1 z)
  | [], _ => by by_cases h : eqv less x z <;> simp [ins, hasl, h]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    unfold ins
    split
    · next hxp =>
      have hpx : eqv less p.1 x = false := by
        rw [eqv_symm hasym hirr htr hinc]; exact less_not_eqv hasym hirr htr hinc hxp
      have htx := tail_apart hasym hirr htr hinc hs (Or.inl hxp)
      have hl : hasl less (p :: t) x = false := by
        simp only [hasl, List.any_cons, hpx, Bool.false_or]; exact htx
      rw [hl]
      by_cases h : eqv less x z <;> simp [h]
    · split
      · next _ hpx =>
        have hpx' : eqv less p.1 x = false := less_not_eqv hasym hirr htr hinc hpx
        have hl : hasl less (p :: t) x = hasl less t x := by
          simp [hasl, hpx']
        have hk : keyl less (p :: t) x = keyl less t x := by
          simp [keyl, hpx']
        rw [hl, hk]
        by_cases hpz : eqv less p.1 z
        · have hxz : eqv less x z = false := by
            cases e : eqv less x z
            · rfl
            · have := eqv_trans hasym hirr htr hinc hpz
                (by rw [eqv_symm hasym hirr htr hinc]; exact e)
              rw [hpx'] at this; exact absurd this (by simp)
          simp [hpz, hxz]
        · rw [List.find?_cons_of_neg (by simpa using hpz), ins_find x y z t ht]
          by_cases h : eqv less x z <;> simp [h, hpz]
      · next h1 h2 =>
        have hpx : eqv less p.1 x = true := by simp [eqv, h1, h2]
        have e := eqv_left hasym hirr htr hinc z hpx
        have hl : hasl less (p :: t) x = true := by simp [hasl, hpx]
        have hk : keyl less (p :: t) x = p.1 := by simp [keyl, hpx]
        rw [hl, hk]
        by_cases h : eqv less x z <;> simp [h, e]

theorem ins_length (x : k) (y : v) : ∀ l : List (k × v), Srt less l →
    (ins less x y l).length = if hasl less l x then l.length else l.length + 1
  | [], _ => by simp [ins, hasl]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    unfold ins
    split
    · next hxp =>
      have hpx : eqv less p.1 x = false := by
        rw [eqv_symm hasym hirr htr hinc]; exact less_not_eqv hasym hirr htr hinc hxp
      have htx := tail_apart hasym hirr htr hinc hs (Or.inl hxp)
      have hl : hasl less (p :: t) x = false := by
        simp only [hasl, List.any_cons, hpx, Bool.false_or]; exact htx
      rw [hl]; simp
    · split
      · next _ hpx =>
        have hpx' : eqv less p.1 x = false := less_not_eqv hasym hirr htr hinc hpx
        have ih := ins_length x y t ht
        simp only [hasl] at ih
        simp only [List.length_cons, ih, hasl, List.any_cons, hpx', Bool.false_or]
        by_cases h : (t.any fun p => eqv less p.fst x) = true <;> simp [h]
      · next h1 h2 =>
        have hpx : eqv less p.1 x = true := by simp [eqv, h1, h2]
        simp [hasl, hpx]

theorem ins_cnt (x : k) (y : v) (z : k) : ∀ l : List (k × v), Srt less l →
    cnt less (ins less x y l) z =
      cnt less l z + (if less x z && !hasl less l x then 1 else 0)
  | [], _ => by by_cases h : less x z <;> simp [ins, cnt, hasl, h]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    unfold ins
    split
    · next hxp =>
      have hpx : eqv less p.1 x = false := by
        rw [eqv_symm hasym hirr htr hinc]; exact less_not_eqv hasym hirr htr hinc hxp
      have htx := tail_apart hasym hirr htr hinc hs (Or.inl hxp)
      have hl : hasl less (p :: t) x = false := by
        simp only [hasl, List.any_cons, hpx, Bool.false_or]; exact htx
      rw [hl]
      by_cases h : less x z <;> simp [cnt, List.filter_cons, h] <;> omega
    · split
      · next _ hpx =>
        have hpx' : eqv less p.1 x = false := less_not_eqv hasym hirr htr hinc hpx
        have ih := ins_cnt x y z t ht
        have hl : hasl less (p :: t) x = hasl less t x := by simp [hasl, hpx']
        rw [hl]
        simp only [cnt] at ih ⊢
        by_cases hp : less p.1 z
        · simp only [List.filter_cons, hp, ite_true, List.length_cons, ih]; omega
        · simp only [List.filter_cons, hp]; simp only [Bool.false_eq_true, ite_false]; rw [ih]
      · next h1 h2 =>
        have hpx : eqv less p.1 x = true := by simp [eqv, h1, h2]
        have hl : hasl less (p :: t) x = true := by simp [hasl, hpx]
        rw [hl]
        simp only [cnt, List.filter_cons]
        by_cases hp : less p.1 z <;> simp [hp]

/-- Whether p is kept when x is deleted, for a p equivalent to z. -/
theorem apart_of_eqv {x z : k} {p : k × v} (h : eqv less p.1 z = true) :
    apart less x p = (less x z || less z x) := by
  simp only [apart, less_right hasym hirr htr hinc h, less_left hasym hirr htr hinc h]

theorem del_has (x z : k) : ∀ l : List (k × v),
    hasl less (l.filter (apart less x)) z = ((less x z || less z x) && hasl less l z)
  | [] => by simp [hasl]
  | p :: t => by
    have ih := del_has x z t
    simp only [hasl] at ih ⊢
    rw [List.filter_cons]
    by_cases hp : eqv less p.1 z
    · have ha := apart_of_eqv hasym hirr htr hinc (x := x) hp
      by_cases hx : (less x z || less z x) = true
      · rw [if_pos (ha.trans hx)]; simp [hp, hx]
      · rw [if_neg (by rw [ha]; exact hx), ih]; simp at hx; simp [hx]
    · have hp' : eqv less p.1 z = false := by simpa using hp
      split <;> simp [ih, hp']

theorem del_find (x z : k) (h : (less x z || less z x) = true) : ∀ l : List (k × v),
    (l.filter (apart less x)).find? (fun p => eqv less p.1 z) =
      l.find? (fun p => eqv less p.1 z)
  | [] => rfl
  | p :: t => by
    have ih := del_find x z h t
    rw [List.filter_cons]
    by_cases hp : eqv less p.1 z
    · have ha := (apart_of_eqv hasym hirr htr hinc (x := x) hp).trans h
      simp [ha, hp]
    · split
      · rw [List.find?_cons_of_neg (by simpa using hp), List.find?_cons_of_neg (by simpa using hp), ih]
      · rw [List.find?_cons_of_neg (by simpa using hp), ih]

theorem keep_all (x : k) : ∀ l : List (k × v), hasl less l x = false →
    l.filter (apart less x) = l
  | [], _ => rfl
  | p :: t, h => by
    simp only [hasl, List.any_cons, Bool.or_eq_false_iff] at h
    have ha : apart less x p = true := by
      cases e : apart less x p
      · simp [apart] at e; simp [eqv, e] at h
      · rfl
    rw [List.filter_cons, if_pos ha, keep_all x t h.2]

theorem del_length (x : k) : ∀ l : List (k × v), Srt less l →
    ((l.filter (apart less x)).length : Int) =
      l.length - (if hasl less l x then 1 else 0)
  | [], _ => by simp [hasl]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    have ih := del_length x t ht
    rw [List.filter_cons]
    by_cases hpx : eqv less p.1 x
    · have ha : apart less x p = false := by simp [eqv, apart] at hpx ⊢; exact ⟨hpx.2, hpx.1⟩
      have htx := tail_apart hasym hirr htr hinc hs (Or.inr hpx)
      rw [if_neg (by simp [ha]), keep_all hasym hirr htr hinc x t htx]
      simp [hasl, hpx]
    · have ha : apart less x p = true := by
        cases e1 : less x p.1 <;> cases e2 : less p.1 x <;> simp_all [eqv, apart]
      have hpx' : eqv less p.1 x = false := by simpa using hpx
      have hl : hasl less (p :: t) x = hasl less t x := by simp [hasl, hpx']
      rw [if_pos ha, hl]
      simp only [List.length_cons]
      cases hh : hasl less t x <;> simp [hh] at ih ⊢ <;> omega

theorem del_cnt (x z : k) : ∀ l : List (k × v), Srt less l →
    (cnt less (l.filter (apart less x)) z : Int) =
      cnt less l z - (if less x z && hasl less l x then 1 else 0)
  | [], _ => by simp [cnt, hasl]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    have ih := del_cnt x z t ht
    simp only [cnt] at ih ⊢
    rw [List.filter_cons]
    by_cases hpx : eqv less p.1 x
    · have ha : apart less x p = false := by simp [eqv, apart] at hpx ⊢; exact ⟨hpx.2, hpx.1⟩
      have htx := tail_apart hasym hirr htr hinc hs (Or.inr hpx)
      rw [if_neg (by simp [ha]), keep_all hasym hirr htr hinc x t htx]
      have hl : hasl less (p :: t) x = true := by simp [hasl, hpx]
      have hz : less p.1 z = less x z := less_left hasym hirr htr hinc hpx
      rw [hl, List.filter_cons, hz]
      by_cases h : less x z <;> simp [h]
    · have ha : apart less x p = true := by
        cases e1 : less x p.1 <;> cases e2 : less p.1 x <;> simp_all [eqv, apart]
      have hpx' : eqv less p.1 x = false := by simpa using hpx
      have hl : hasl less (p :: t) x = hasl less t x := by simp [hasl, hpx']
      rw [if_pos ha, hl, List.filter_cons, List.filter_cons]
      by_cases hp : less p.1 z
      · simp only [hp, ite_true, List.length_cons]
        cases hh : (less x z && hasl less t x) <;> simp [hh] at ih ⊢ <;> omega
      · have hp' : less p.1 z = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]; exact ih

theorem cnt_zero (z : k) (t : List (k × v)) (h : ∀ r ∈ t, less r.1 z = false) :
    cnt less t z = 0 := by
  simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro r hr; simp [h r hr]

theorem cnt_le (z : k) (l : List (k × v)) : cnt less l z ≤ l.length := by
  simp only [cnt]; exact List.length_filter_le _ _

theorem rank_high (x : k) : ∀ l : List (k × v), Srt less l →
    cnt less l x + (if hasl less l x then 1 else 0) ≤ l.length
  | [], _ => by simp [cnt, hasl]
  | p :: t, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    have ih := rank_high x t ht
    by_cases hpx : less p.1 x
    · have hpx' : eqv less p.1 x = false := less_not_eqv hasym hirr htr hinc hpx
      have hl : hasl less (p :: t) x = hasl less t x := by simp [hasl, hpx']
      rw [hl]
      simp only [cnt, List.filter_cons, hpx, ite_true, List.length_cons] at ih ⊢
      cases hh : hasl less t x <;> simp [hh] at ih ⊢ <;> omega
    · by_cases hxp : less x p.1
      · have htx := tail_apart hasym hirr htr hinc hs (Or.inl hxp)
        have hpx' : eqv less p.1 x = false := by
          rw [eqv_symm hasym hirr htr hinc]; exact less_not_eqv hasym hirr htr hinc hxp
        have hl : hasl less (p :: t) x = false := by
          simp only [hasl, List.any_cons, hpx', Bool.false_or]; exact htx
        have := cnt_le hasym hirr htr hinc x t
        simp only [cnt, List.filter_cons, hpx, hl] at this ⊢
        simp; omega
      · have := cnt_le hasym hirr htr hinc x t
        have hpe : eqv less p.1 x = true := by simp [eqv, hpx, hxp]
        simp only [cnt, List.filter_cons, hpx, hasl, List.any_cons, hpe] at this ⊢
        simp; omega

theorem rank_nth : ∀ (l : List (k × v)) (i : Nat) (hi : i < l.length), Srt less l →
    cnt less l (l[i]).1 = i
  | [], i, hi, _ => by simp at hi
  | p :: t, 0, _, hs => by
    simp only [List.getElem_cons_zero, cnt, List.filter_cons, hirr]
    simp only [Bool.false_eq_true, ite_false]
    exact cnt_zero hasym hirr htr hinc p.1 t
      (fun r hr => hasym _ _ (head_less hasym hirr htr hinc hs hr))
  | p :: t, j + 1, hi, hs => by
    have ht := (List.pairwise_cons.mp hs).2
    have hj : j < t.length := by simpa using hi
    have hl := head_less hasym hirr htr hinc hs (List.getElem_mem hj)
    simp only [List.getElem_cons_succ, cnt, List.filter_cons, hl, ite_true, List.length_cons]
    have := rank_nth t j hj ht
    simp only [cnt] at this; rw [this]

theorem nth_keyl [Inhabited k] (x : k) : ∀ l : List (k × v), Srt less l → hasl less l x = true →
    ((l[cnt less l x]?).map Prod.fst).getD default = keyl less l x
  | [], _, h => by simp [hasl] at h
  | p :: t, hs, h => by
    have ht := (List.pairwise_cons.mp hs).2
    by_cases hpx : less p.1 x
    · have hpx' : eqv less p.1 x = false := less_not_eqv hasym hirr htr hinc hpx
      have h' : hasl less t x = true := by simpa [hasl, hpx'] using h
      have := nth_keyl x t ht h'
      simp only [cnt, List.filter_cons, hpx, ite_true, List.length_cons,
        List.getElem?_cons_succ] at this ⊢
      rw [this]; simp [keyl, hpx']
    · by_cases hxp : less x p.1
      · have htx := tail_apart hasym hirr htr hinc hs (Or.inl hxp)
        have hpx' : eqv less p.1 x = false := by
          rw [eqv_symm hasym hirr htr hinc]; exact less_not_eqv hasym hirr htr hinc hxp
        simp [hasl, hpx'] at h htx
        obtain ⟨a, ⟨b, hab⟩, he⟩ := h
        rw [htx a b hab] at he; exact absurd he (by simp)
      · have hpe : eqv less p.1 x = true := by simp [eqv, hpx, hxp]
        have h0 : cnt less t x = 0 := cnt_zero hasym hirr htr hinc x t (fun r hr => by
          have := head_less hasym hirr htr hinc hs hr
          rw [less_left hasym hirr htr hinc hpe] at this
          exact hasym _ _ this)
        simp only [cnt] at h0
        simp only [cnt, List.filter_cons, hpx]
        simp only [Bool.false_eq_true, ite_false, h0]
        simp [keyl, hpe]
end

/-- The model: entries sorted by less, so no two keys are equivalent. -/
def model {k v : Type} (less : k → k → Bool) (same : k → k → Bool)
    (hasym : ∀ a b : k, less a b = true → less b a = false)
    (hirr : ∀ a : k, less a a = false)
    (htr : ∀ a b c : k, less a b = true → less b c = true → less a c = true)
    (hinc : ∀ a b c : k, less a b = false → less b a = false → less b c = false →
      less c b = false → less a c = false ∧ less c a = false)
    [Inhabited k] [Inhabited v] : Pia.Theory.Sorted.Sorted k same less v where
  map := { l : List (k × v) // Srt less l }
  empty := ⟨[], List.Pairwise.nil⟩
  has m z := hasl less m.1 z
  get m z := getl less m.1 z
  key m z := keyl less m.1 z
  size m := m.1.length
  put m x y := ⟨ins less x y m.1, ins_sorted hasym hirr htr hinc x y m.1 m.2⟩
  del m x := ⟨m.1.filter (apart less x), m.2.sublist List.filter_sublist⟩
  below m z := cnt less m.1 z
  nth m i := if 0 ≤ i then ((m.1[i.toNat]?).map Prod.fst).getD default else default
  empty_has _ := rfl
  empty_size := rfl
  size_low _ := by omega
  class_has m x z h := by
    have he : eqv less x z = true := by simp [eqv, h.1, h.2]
    show hasl _ _ _ = hasl _ _ _
    simp only [hasl]; rw [pred_eqv hasym hirr htr hinc he]
  class_get m x z h := by
    have he : eqv less x z = true := by simp [eqv, h.1, h.2]
    show getl _ _ _ = getl _ _ _
    simp only [getl]; rw [pred_eqv hasym hirr htr hinc he]
  class_key m x z h := by
    have he : eqv less x z = true := by simp [eqv, h.1, h.2.1]
    have hx : hasl less m.1 z = true := by
      have := h.2.2; simp only [hasl] at this ⊢; rwa [← pred_eqv hasym hirr htr hinc he]
    show keyl _ _ _ = keyl _ _ _
    simp only [keyl]; rw [pred_eqv hasym hirr htr hinc he]
    cases hf : List.find? (fun p => eqv less p.fst z) m.val with
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp hx
      exact absurd hp (hf a ha)
    | some p => rfl
  class_below m x z h := by
    have he : eqv less x z = true := by simp [eqv, h.1, h.2]
    show ((cnt _ _ _ : Nat) : Int) = (cnt _ _ _ : Nat)
    simp only [cnt]; rw [pred_less hasym hirr htr hinc he]
  key_equiv m x h := by
    show less (keyl _ _ _) x = false ∧ less x (keyl _ _ _) = false
    simp only [keyl]
    cases hf : List.find? (fun p => eqv less p.fst x) m.val with
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
      exact absurd hp (hf a ha)
    | some p =>
      have := List.find?_some hf
      simp [eqv] at this; simpa using this
  put_has m x y z := by
    show hasl _ _ _ = _
    rw [ins_has hasym hirr htr hinc]
    simp [eqv]
  put_get m x y z := by
    show getl _ _ _ = _
    simp only [getl]; rw [ins_find hasym hirr htr hinc x y z m.1 m.2]
    by_cases h : less x z = false ∧ less z x = false
    · have he : eqv less x z = true := by simp [eqv, h.1, h.2]
      rw [dif_pos h]; simp [he]
    · have he : eqv less x z = false := by
        simp only [eqv]; cases e1 : less x z <;> cases e2 : less z x <;> simp_all
      rw [dite_eq_right_of_eq_false (eq_false h)]; simp [he]
  put_key m x y z := by
    show keyl _ _ _ = _
    simp only [keyl]; rw [ins_find hasym hirr htr hinc x y z m.1 m.2]
    by_cases h : less x z = false ∧ less z x = false
    · have he : eqv less x z = true := by simp [eqv, h.1, h.2]
      rw [dif_pos h]; simp only [he, ite_true]
      show _ = (if h : hasl less m.1 x = true then keyl less m.1 x else x)
      by_cases hh : hasl less m.1 x = true <;> simp [hh]
    · have he : eqv less x z = false := by
        simp only [eqv]; cases e1 : less x z <;> cases e2 : less z x <;> simp_all
      rw [dite_eq_right_of_eq_false (eq_false h)]; simp [he]
  put_size m x y := by
    show (((ins less x y m.1).length : Nat) : Int) = _
    rw [ins_length hasym hirr htr hinc x y m.1 m.2]
    show _ = (if h : hasl less m.1 x = true then (m.1.length : Int) else m.1.length + 1)
    by_cases hh : hasl less m.1 x = true <;> simp [hh]
  put_below m x y z := by
    show ((cnt less (ins less x y m.1) z : Nat) : Int) = _
    rw [ins_cnt hasym hirr htr hinc x y z m.1 m.2]
    show _ = (if h : less x z = true ∧ hasl less m.1 x = false
      then (cnt less m.1 z : Int) + 1 else cnt less m.1 z)
    by_cases h1 : less x z = true <;> by_cases h2 : hasl less m.1 x = true <;> simp [h1, h2]
  del_has m x z := del_has hasym hirr htr hinc x z m.1
  del_get m x z h := by
    have h' : (less x z || less z x) = true := by rcases h with h | h <;> simp [h]
    constructor
    · show getl _ _ _ = getl _ _ _
      simp only [getl]; rw [del_find hasym hirr htr hinc x z h']
    · show keyl _ _ _ = keyl _ _ _
      simp only [keyl]; rw [del_find hasym hirr htr hinc x z h']
  del_size m x := by
    show (((m.1.filter (apart less x)).length : Nat) : Int) = _
    rw [del_length hasym hirr htr hinc x m.1 m.2]
    show _ = (if h : hasl less m.1 x = true then (m.1.length : Int) - 1 else m.1.length)
    by_cases hh : hasl less m.1 x = true <;> simp [hh]
  del_below m x z := by
    show ((cnt less (m.1.filter (apart less x)) z : Nat) : Int) = _
    rw [del_cnt hasym hirr htr hinc x z m.1 m.2]
    show _ = (if h : less x z = true ∧ hasl less m.1 x = true
      then (cnt less m.1 z : Int) - 1 else cnt less m.1 z)
    by_cases h1 : less x z = true <;> by_cases h2 : hasl less m.1 x = true <;> simp [h1, h2]
  below_low _ _ := by omega
  below_high m x := by
    have := rank_high hasym hirr htr hinc x m.1 m.2
    show ((cnt less m.1 x : Nat) : Int) +
      (if h : hasl less m.1 x = true then (1 : Int) else 0) ≤ (m.1.length : Int)
    by_cases hh : hasl less m.1 x = true <;> simp [hh] at this ⊢ <;> omega
  nth_rank m i h := by
    have hi : i.toNat < m.1.length := by
      have := h.2; change i < (m.1.length : Int) at this; omega
    have hn : (if 0 ≤ i then ((m.1[i.toNat]?).map Prod.fst).getD default else default) =
        (m.1[i.toNat]).1 := by
      rw [if_pos h.1, List.getElem?_eq_getElem hi]; rfl
    show hasl less m.1 _ = true ∧ ((cnt less m.1 _ : Nat) : Int) = i
    rw [hn]
    constructor
    · simp only [hasl, List.any_eq_true]
      exact ⟨m.1[i.toNat], List.getElem_mem hi, eqv_refl hasym hirr htr hinc _⟩
    · rw [rank_nth hasym hirr htr hinc m.1 i.toNat hi m.2]; omega
  nth_key m x h := by
    show (if 0 ≤ ((cnt less m.1 x : Nat) : Int) then
      ((m.1[((cnt less m.1 x : Nat) : Int).toNat]?).map Prod.fst).getD default
      else default) = keyl less m.1 x
    rw [if_pos (by omega), Int.toNat_natCast]
    exact nth_keyl hasym hirr htr hinc x m.1 m.2 h

theorem lists : Pia.Theory.Sorted.lists := by
  intro k same less v _ _ _ _ _ hasym hirr htr hinc _
  exact ⟨model less same hasym hirr htr hinc, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end SortedProofs
