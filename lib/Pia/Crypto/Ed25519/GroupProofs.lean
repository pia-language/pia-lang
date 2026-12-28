-- The Lean model of Pia.Crypto.Ed25519.Group (ADR 0061): the points of
-- edwards25519 are a commutative group.
--
-- 2^255 - 19 is prime by a chain of Pratt certificates, whose powers the
-- kernel computes. Over the field of numbers modulo it, a sum of two points
-- of the curve never divides by zero, since -1 has a root there and d has
-- none, so the sum is on the curve; and it is associative, which clearing
-- the denominators leaves as an identity of polynomials. The rest carries
-- those facts to the four numbers that a program computes with.
-- pia_lean_proof checks this against Group.pia.

import Statements
import Mathlib

namespace GroupProofs
/-- a^n mod p by squaring, for the kernel to run. -/
def pm (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % p
  | f+1, a, n => if n % 2 = 1 then a * pm p f (a*a % p) (n/2) % p else pm p f (a*a % p) (n/2)

theorem pm_spec (p : Nat) : ∀ f a n, n < 2^f → pm p f a n = a^n % p := by
  intro f
  induction f with
  | zero => intro a n h; have : n = 0 := by omega
            subst this; simp [pm]
  | succ f ih =>
    intro a n h
    have hn : n/2 < 2^f := by rw [pow_succ] at h; omega
    have e : (a*a % p)^(n/2) % p = (a^2)^(n/2) % p := by rw [← Nat.pow_mod, sq]
    unfold pm
    rw [ih _ _ hn, e, ← pow_mul]
    split
    · rename_i h1
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      congr 2; omega
    · congr 2; omega

theorem pratt (p a : Nat) (l : List Nat) (hl : ∀ q ∈ l, Nat.Prime q) (h1 : 1 < p ∧ p < 2^256)
    (hprod : l.prod = p - 1) (ha : pm p 256 a (p-1) = 1)
    (hq : ∀ q ∈ l, pm p 256 a ((p-1)/q) ≠ 1) : Nat.Prime p := by
  have cast : ∀ n, n < 2^256 → ((a : ZMod p)^n = 1 ↔ pm p 256 a n = 1) := by
    intro n hn
    rw [pm_spec p 256 a n hn]
    have : ((a:ZMod p)^n = 1) ↔ ((a^n : Nat) : ZMod p) = ((1:Nat) : ZMod p) := by push_cast; rfl
    rw [this, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1.1]
  apply lucas_primality p (a : ZMod p)
  · exact (cast _ (by omega)).2 ha
  · intro q hp hd hc
    have : q ∈ l := by
      rw [← hprod] at hd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hp.prime).1 hd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hl r hr)).1 hqr]
    exact hq q this ((cast _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).1 hc)

theorem p0 : Nat.Prime 31757755568855353 := by
  refine pratt 31757755568855353 10 [2, 2, 2, 3, 31, 107, 223, 4153, 430751] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem p1 : Nat.Prime 2773320623 := by
  refine pratt 2773320623 5 [2, 2437, 569003] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem p2 : Nat.Prime 72106336199 := by
  refine pratt 72106336199 7 [2, 13, 2773320623] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p1

theorem p3 : Nat.Prime 1919519569386763 := by
  refine pratt 1919519569386763 2 [2, 3, 7, 19, 47, 47, 127, 8574133] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem p4 : Nat.Prime 75445702479781427272750846543864801 := by
  refine pratt 75445702479781427272750846543864801 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 75707, 72106336199, 1919519569386763] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p2
  · exact p3

theorem p5 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 := by
  refine pratt 74058212732561358302231226437062788676166966415465897661863160754340907 2 [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p0
  · exact p4

theorem p6 : Nat.Prime 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
  refine pratt 57896044618658097711785492504343953926634992332820282019728792003956564819949 2 [2, 2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p5

/-! ### The curve over a field -/
section field
variable {F : Type} [Field F] (d : F)

def On (u v : F) : Prop := -u^2 + v^2 = 1 + d*u^2*v^2

theorem complete {d : F} (i x1 y1 x2 y2 : F) (two : (2:F) ≠ 0) (hi : i*i = -1)
    (hd : ∀ r, r*r ≠ d) (h1 : On d x1 y1) (h2 : On d x2 y2) :
    1 + d*x1*x2*y1*y2 ≠ 0 ∧ 1 - d*x1*x2*y1*y2 ≠ 0 := by
  unfold On at h1 h2
  have key : ∀ e : F, e*e = 1 → d*x1*x2*y1*y2 = e → False := by
    intro e he hk
    have hx : x1 ≠ 0 := by rintro rfl; simp at hk; rw [← hk] at he; simp at he
    have hy : y1 ≠ 0 := by rintro rfl; simp at hk; rw [← hk] at he; simp at he
    have hy2 : y2 ≠ 0 := by rintro rfl; simp at hk; rw [← hk] at he; simp at he
    have a : (i*x1 + e*y1)^2 = d*(x1*y1*(i*x2+y2))^2 := by
      linear_combination h1 + (x1^2 - d*x1^2*y1^2*x2^2)*hi + (y1^2-1)*he - d*x1^2*y1^2*h2 -
        (2*i*x1*y1 + e + d*x1*x2*y1*y2)*hk
    have b : (i*x1 - e*y1)^2 = d*(x1*y1*(i*x2-y2))^2 := by
      linear_combination h1 + (x1^2 - d*x1^2*y1^2*x2^2)*hi + (y1^2-1)*he - d*x1^2*y1^2*h2 -
        (-2*i*x1*y1 + e + d*x1*x2*y1*y2)*hk
    have fin : ∀ u v : F, v ≠ 0 → u^2 = d*(x1*y1*v)^2 → False := by
      intro u v hv h
      apply hd (u/(x1*y1*v))
      field_simp
      linear_combination h
    by_cases c : i*x2+y2 = 0
    · apply fin _ _ _ b
      intro c'
      apply hy2
      have : 2*y2 = 0 := by linear_combination c - c'
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h two
      · exact h
    · exact fin _ _ c a
  constructor
  · intro h; exact key (-1) (by ring) (by linear_combination h)
  · intro h; exact key 1 (by ring) (by linear_combination -h)

/-- Edwards's sum, coordinate by coordinate. -/
def ax (x1 y1 x2 y2 : F) : F := (x1*y2+y1*x2)/(1 + d*x1*x2*y1*y2)
def ay (x1 y1 x2 y2 : F) : F := (y1*y2+x1*x2)/(1 - d*x1*x2*y1*y2)

theorem closed_cleared {d x1 y1 x2 y2 : F} (h1 : -x1^2+y1^2 = 1 + d*x1^2*y1^2)
    (h2 : -x2^2+y2^2 = 1 + d*x2^2*y2^2) :
    -(x1*y2+y1*x2)^2*(1 - d*x1*x2*y1*y2)^2 + (y1*y2+x1*x2)^2*(1 + d*x1*x2*y1*y2)^2
      = (1 + d*x1*x2*y1*y2)^2*(1 - d*x1*x2*y1*y2)^2 + d*(x1*y2+y1*x2)^2*(y1*y2+x1*x2)^2 := by
  grind

theorem closed {x1 y1 x2 y2 : F} (h1 : On d x1 y1) (h2 : On d x2 y2)
    (hp : 1 + d*x1*x2*y1*y2 ≠ 0) (hm : 1 - d*x1*x2*y1*y2 ≠ 0) :
    On d (ax d x1 y1 x2 y2) (ay d x1 y1 x2 y2) := by
  have h := closed_cleared h1 h2
  unfold On ax ay
  generalize 1 + d*x1*x2*y1*y2 = p at *
  generalize 1 - d*x1*x2*y1*y2 = m at *
  field_simp
  linear_combination h

theorem assoc_x {d x1 y1 x2 y2 x3 y3 : F} (h1 : -x1^2+y1^2 = 1 + d*x1^2*y1^2)
    (h2 : -x2^2+y2^2 = 1 + d*x2^2*y2^2) (h3 : -x3^2+y3^2 = 1 + d*x3^2*y3^2) :
    let k := d*x1*x2*y1*y2
    let l := d*x2*x3*y2*y3
    let u := x1*y2+y1*x2
    let v := y1*y2+x1*x2
    let s := x2*y3+y2*x3
    let t := y2*y3+x2*x3
    (u*(1-k)*y3 + v*(1+k)*x3)*((1+l)*(1-l)+d*x1*y1*s*t)
      = (x1*t*(1+l) + y1*s*(1-l))*((1+k)*(1-k)+d*u*v*x3*y3) := by
  intros
  grind

theorem assoc_y {d x1 y1 x2 y2 x3 y3 : F} (h1 : -x1^2+y1^2 = 1 + d*x1^2*y1^2)
    (h2 : -x2^2+y2^2 = 1 + d*x2^2*y2^2) (h3 : -x3^2+y3^2 = 1 + d*x3^2*y3^2) :
    let k := d*x1*x2*y1*y2
    let l := d*x2*x3*y2*y3
    let u := x1*y2+y1*x2
    let v := y1*y2+x1*x2
    let s := x2*y3+y2*x3
    let t := y2*y3+x2*x3
    (v*(1+k)*y3 + u*(1-k)*x3)*((1+l)*(1-l)-d*x1*y1*s*t)
      = (y1*t*(1+l) + x1*s*(1-l))*((1+k)*(1-k)-d*u*v*x3*y3) := by
  intros
  grind
end field

/-! ### The numbers modulo p -/
abbrev p : Nat := 57896044618658097711785492504343953926634992332820282019728792003956564819949
instance : Fact (Nat.Prime p) := ⟨p6⟩
abbrev F := ZMod p
abbrev dn : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
def d : F := (dn : F)

theorem two_ne : (2 : F) ≠ 0 := by
  have : ((2:Nat) : F) ≠ ((0:Nat) : F) := by
    rw [Ne, ZMod.natCast_eq_natCast_iff, Nat.ModEq]; decide
  simpa using this

theorem cast_pow (a n : Nat) (h : n < 2^256) : ((a:F))^n = ((pm p 256 a n : Nat) : F) := by
  rw [pm_spec p 256 a n h, ZMod.natCast_mod]; push_cast; rfl

/-- A root of -1: 2 to the (p - 1) / 4. -/
theorem root_ex : ∃ i : F, i*i = -1 := by
  refine ⟨(2:F)^((p-1)/4), ?_⟩
  rw [← pow_add]
  have h := cast_pow 2 ((p-1)/4 + (p-1)/4) (by decide +kernel)
  have h' : pm p 256 2 ((p-1)/4 + (p-1)/4) = p - 1 := by decide +kernel
  rw [h'] at h
  have : ((p - 1 : Nat) : F) = -1 := by
    rw [Nat.cast_sub (by decide), ZMod.natCast_self]; simp
  rw [this] at h
  exact_mod_cast h

theorem no_root : ∀ r : F, r*r ≠ d := by
  intro r hr
  have hd0 : d ≠ 0 := by
    unfold d
    have : ((dn:Nat) : F) ≠ ((0:Nat) : F) := by
      rw [Ne, ZMod.natCast_eq_natCast_iff, Nat.ModEq]; decide
    simpa using this
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hd0 hr.symm
  have h := cast_pow dn ((p-1)/2) (by decide +kernel)
  have h' : pm p 256 dn ((p-1)/2) = p - 1 := by decide +kernel
  rw [h'] at h
  have e : ((dn:Nat) : F) = r^2 := by rw [sq, hr]; rfl
  have f : r^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have g : 2*((p-1)/2) = p-1 := by decide +kernel
  rw [e, ← pow_mul, g, f] at h
  have m : ((p - 1 : Nat) : F) = -1 := by
    rw [Nat.cast_sub (by decide), ZMod.natCast_self]; simp
  rw [m] at h
  exact two_ne (by linear_combination h)

theorem whole {x1 y1 x2 y2 : F} (h1 : On d x1 y1) (h2 : On d x2 y2) :
    1 + d*x1*x2*y1*y2 ≠ 0 ∧ 1 - d*x1*x2*y1*y2 ≠ 0 := by
  obtain ⟨i, hi⟩ := root_ex
  exact complete i x1 y1 x2 y2 two_ne hi no_root h1 h2

/-! ### The group -/
def Pt := { q : F × F // On d q.1 q.2 }

@[ext] theorem Pt.ext' {a b : Pt} (h1 : a.1.1 = b.1.1) (h2 : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h1 h2)

def Pt.add (a b : Pt) : Pt :=
  ⟨(ax d a.1.1 a.1.2 b.1.1 b.1.2, ay d a.1.1 a.1.2 b.1.1 b.1.2),
    closed d a.2 b.2 (whole a.2 b.2).1 (whole a.2 b.2).2⟩
def Pt.zero : Pt := ⟨(0, 1), by simp [On]⟩
def Pt.neg (a : Pt) : Pt := ⟨(-a.1.1, a.1.2), by have := a.2; unfold On at *; simpa using this⟩

theorem ax_div (u v P M x y : F) (hP : P ≠ 0) (hM : M ≠ 0) :
    ax d (u/P) (v/M) x y = (u*M*y + v*P*x)/(P*M + d*u*v*x*y) := by
  unfold ax
  rw [← mul_div_mul_right _ _ (mul_ne_zero hP hM)]
  congr 1 <;> field_simp

theorem ay_div (u v P M x y : F) (hP : P ≠ 0) (hM : M ≠ 0) :
    ay d (u/P) (v/M) x y = (v*P*y + u*M*x)/(P*M - d*u*v*x*y) := by
  unfold ay
  rw [← mul_div_mul_right _ _ (mul_ne_zero hP hM)]
  congr 1 <;> field_simp

theorem den_div {u v P M x y : F} (hP : P ≠ 0) (hM : M ≠ 0)
    (h : 1 + d*(u/P)*x*(v/M)*y ≠ 0 ∧ 1 - d*(u/P)*x*(v/M)*y ≠ 0) :
    P*M + d*u*v*x*y ≠ 0 ∧ P*M - d*u*v*x*y ≠ 0 := by
  have a : P*M + d*u*v*x*y = (P*M)*(1 + d*(u/P)*x*(v/M)*y) := by field_simp
  have b : P*M - d*u*v*x*y = (P*M)*(1 - d*(u/P)*x*(v/M)*y) := by field_simp
  rw [a, b]
  exact ⟨mul_ne_zero (mul_ne_zero hP hM) h.1, mul_ne_zero (mul_ne_zero hP hM) h.2⟩

theorem ax_comm (a b x y : F) : ax d a b x y = ax d x y a b := by
  unfold ax; congr 1 <;> ring
theorem ay_comm (a b x y : F) : ay d a b x y = ay d x y a b := by
  unfold ay; congr 1 <;> ring

theorem Pt.add_assoc (a b c : Pt) : (a.add b).add c = a.add (b.add c) := by
  obtain ⟨⟨x1, y1⟩, h1⟩ := a
  obtain ⟨⟨x2, y2⟩, h2⟩ := b
  obtain ⟨⟨x3, y3⟩, h3⟩ := c
  have ab := whole h1 h2
  have bc := whole h2 h3
  have l := den_div ab.1 ab.2 (whole (closed d h1 h2 ab.1 ab.2) h3)
  have r := den_div bc.1 bc.2 (whole (closed d h2 h3 bc.1 bc.2) h1)
  have X := assoc_x h1 h2 h3
  have Y := assoc_y h1 h2 h3
  simp only at X Y l r
  apply Pt.ext'
  · show ax d (ax d x1 y1 x2 y2) (ay d x1 y1 x2 y2) x3 y3
      = ax d x1 y1 (ax d x2 y2 x3 y3) (ay d x2 y2 x3 y3)
    have L : ax d (ax d x1 y1 x2 y2) (ay d x1 y1 x2 y2) x3 y3 = _ :=
      ax_div (x1*y2+y1*x2) (y1*y2+x1*x2) _ _ x3 y3 ab.1 ab.2
    have R : ax d (ax d x2 y2 x3 y3) (ay d x2 y2 x3 y3) x1 y1 = _ :=
      ax_div (x2*y3+y2*x3) (y2*y3+x2*x3) _ _ x1 y1 bc.1 bc.2
    rw [ax_comm x1 y1 (ax d x2 y2 x3 y3), L, R, div_eq_div_iff l.1 r.1]
    linear_combination X
  · show ay d (ax d x1 y1 x2 y2) (ay d x1 y1 x2 y2) x3 y3
      = ay d x1 y1 (ax d x2 y2 x3 y3) (ay d x2 y2 x3 y3)
    have L : ay d (ax d x1 y1 x2 y2) (ay d x1 y1 x2 y2) x3 y3 = _ :=
      ay_div (x1*y2+y1*x2) (y1*y2+x1*x2) _ _ x3 y3 ab.1 ab.2
    have R : ay d (ax d x2 y2 x3 y3) (ay d x2 y2 x3 y3) x1 y1 = _ :=
      ay_div (x2*y3+y2*x3) (y2*y3+x2*x3) _ _ x1 y1 bc.1 bc.2
    rw [ay_comm x1 y1 (ax d x2 y2 x3 y3), L, R, div_eq_div_iff l.2 r.2]
    linear_combination Y

theorem Pt.add_comm (a b : Pt) : a.add b = b.add a := by
  apply Pt.ext' <;> simp only [Pt.add, ax, ay] <;> congr 1 <;> ring

theorem Pt.add_zero (a : Pt) : a.add Pt.zero = a := by
  apply Pt.ext' <;> simp [Pt.add, Pt.zero, ax, ay]

theorem Pt.add_neg (a : Pt) : a.add a.neg = Pt.zero := by
  have h := whole a.2 a.neg.2
  have o := a.2
  unfold On at o
  apply Pt.ext' <;> simp only [Pt.add, Pt.zero, Pt.neg, ax, ay] at *
  · rw [div_eq_zero_iff]; left; ring
  · rw [div_eq_one_iff_eq h.2]; linear_combination o

instance : Add Pt := ⟨Pt.add⟩
instance : Zero Pt := ⟨Pt.zero⟩
instance : Neg Pt := ⟨Pt.neg⟩
instance : AddCommGroup Pt where
  add_assoc := Pt.add_assoc
  add_comm := Pt.add_comm
  add_zero := Pt.add_zero
  zero_add a := (Pt.add_comm _ _).trans (Pt.add_zero a)
  neg_add_cancel a := (Pt.add_comm _ _).trans (Pt.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_x (a b : Pt) : (a + b).1.1 = ax d a.1.1 a.1.2 b.1.1 b.1.2 := rfl
theorem add_y (a b : Pt) : (a + b).1.2 = ay d a.1.1 a.1.2 b.1.1 b.1.2 := rfl
theorem neg_x (a : Pt) : (-a).1.1 = -a.1.1 := rfl
theorem neg_y (a : Pt) : (-a).1.2 = a.1.2 := rfl
theorem zero_x : (0 : Pt).1.1 = 0 := rfl
theorem zero_y : (0 : Pt).1.2 = 1 := rfl

/-! ### Four numbers for a point -/
/-- X, Y, Z and T stand for the point q. -/
def Holds (q : Pt) (X Y Z T : F) : Prop :=
  Z ≠ 0 ∧ X = q.1.1*Z ∧ Y = q.1.2*Z ∧ T = q.1.1*q.1.2*Z

theorem Holds.unique {q r : Pt} {X Y Z T : F} (h : Holds q X Y Z T) (h' : Holds r X Y Z T) :
    q = r :=
  Pt.ext' (mul_right_cancel₀ h.1 (h.2.1.symm.trans h'.2.1))
    (mul_right_cancel₀ h.1 (h.2.2.1.symm.trans h'.2.2.1))

theorem four_ne : (4 : F) ≠ 0 := by
  have : (4:F) = 2*2 := by norm_num
  rw [this]; exact mul_ne_zero two_ne two_ne

/-- The four products of a sum, up to a factor s = Z Z'. -/
theorem holds_sum {q r : Pt} {s a b c e : F} (hs : s ≠ 0)
    (hba : b - a = 2*s*(q.1.1*r.1.2+q.1.2*r.1.1)) (hab : b + a = 2*s*(q.1.2*r.1.2+q.1.1*r.1.1))
    (hc : c = 2*s*(d*q.1.1*r.1.1*q.1.2*r.1.2)) (he : e = 2*s) :
    Holds (q + r) ((b-a)*(e-c)) ((e+c)*(b+a)) ((e-c)*(e+c)) ((b-a)*(b+a)) := by
  have w := whole q.2 r.2
  have m : e - c = 2*s*(1 - d*q.1.1*r.1.1*q.1.2*r.1.2) := by rw [hc, he]; ring
  have n : e + c = 2*s*(1 + d*q.1.1*r.1.1*q.1.2*r.1.2) := by rw [hc, he]; ring
  have t : 2*s ≠ 0 := mul_ne_zero two_ne hs
  unfold Holds
  rw [add_x, add_y, m, n, hba, hab]
  unfold ax ay
  generalize 1 + d*q.1.1*r.1.1*q.1.2*r.1.2 = P at *
  generalize 1 - d*q.1.1*r.1.1*q.1.2*r.1.2 = M at *
  obtain ⟨hP, hM⟩ := w
  refine ⟨mul_ne_zero (mul_ne_zero t hM) (mul_ne_zero t hP), ?_, ?_, ?_⟩ <;> field_simp

theorem holds_double {q : Pt} {X Y Z T : F} (h : Holds q X Y Z T) :
    Holds (q + q) ((X*X+Y*Y-(X+Y)*(X+Y))*(Z*Z+Z*Z+(X*X-Y*Y))) ((X*X-Y*Y)*(X*X+Y*Y))
      ((Z*Z+Z*Z+(X*X-Y*Y))*(X*X-Y*Y)) ((X*X+Y*Y-(X+Y)*(X+Y))*(X*X+Y*Y)) := by
  obtain ⟨hz, hx, hy, -⟩ := h
  have w := whole q.2 q.2
  have o := q.2
  unfold On at o
  have g : X*X - Y*Y = -(Z*Z)*(1 + d*q.1.1*q.1.1*q.1.2*q.1.2) := by
    rw [hx, hy]; linear_combination (-(Z*Z))*o
  have f : Z*Z+Z*Z+(X*X-Y*Y) = Z*Z*(1 - d*q.1.1*q.1.1*q.1.2*q.1.2) := by rw [g]; ring
  have e : X*X+Y*Y-(X+Y)*(X+Y) = -(Z*Z)*(q.1.1*q.1.2+q.1.2*q.1.1) := by rw [hx, hy]; ring
  have k : X*X+Y*Y = Z*Z*(q.1.2*q.1.2+q.1.1*q.1.1) := by rw [hx, hy]; ring
  unfold Holds
  rw [add_x, add_y, f, g, e, k]
  unfold ax ay
  generalize 1 + d*q.1.1*q.1.1*q.1.2*q.1.2 = P at *
  generalize 1 - d*q.1.1*q.1.1*q.1.2*q.1.2 = M at *
  obtain ⟨hP, hM⟩ := w
  have hzz := mul_ne_zero hz hz
  refine ⟨mul_ne_zero (mul_ne_zero hzz hM) (mul_ne_zero (neg_ne_zero.2 hzz) hP), ?_, ?_, ?_⟩ <;>
    field_simp

theorem holds_eq {q r : Pt} {X Y Z T X' Y' Z' T' : F} (h : Holds q X Y Z T)
    (h' : Holds r X' Y' Z' T') : q = r ↔ X*Z' = X'*Z ∧ Y*Z' = Y'*Z := by
  obtain ⟨hz, hx, hy, -⟩ := h
  obtain ⟨hz', hx', hy', -⟩ := h'
  have s := mul_ne_zero hz hz'
  constructor
  · rintro rfl
    rw [hx, hy, hx', hy']; constructor <;> ring
  · rintro ⟨a, b⟩
    rw [hx, hx'] at a
    rw [hy, hy'] at b
    exact Pt.ext' (mul_right_cancel₀ s (by linear_combination a))
      (mul_right_cancel₀ s (by linear_combination b))

/-- A point from x and y with x^2 (d y^2 + 1) = y^2 - 1. -/
theorem holds_root {x y : F} {n : Nat} (hn : n + 1 = p - 1)
    (h : x*x = (y*y-1)*(d*(y*y)+1)^n) :
    ∃ q : Pt, Holds q x y 1 (x*y) := by
  have v : d*(y*y)+1 ≠ 0 := by
    intro hv
    obtain ⟨i, hi⟩ := root_ex
    have hy : y ≠ 0 := by rintro rfl; simp at hv
    apply no_root (i/y)
    field_simp
    linear_combination hi - hv
  have w : (d*(y*y)+1)*(d*(y*y)+1)^n = 1 := by
    rw [← pow_succ', hn]
    exact ZMod.pow_card_sub_one_eq_one v
  refine ⟨⟨(x, y), ?_⟩, one_ne_zero, by simp, by simp, by simp⟩
  show On d x y
  unfold On
  linear_combination (-(d*(y*y)+1))*h - (y*y-1)*w

set_option maxRecDepth 4000
/-! ### The theory -/
open Classical in
noncomputable def good (x y z t : Int) : Bool := decide (∃ q, Holds q (x:F) (y:F) (z:F) (t:F))
open Classical in
noncomputable def point (x y z t : Int) : Pt :=
  if h : ∃ q, Holds q (x:F) (y:F) (z:F) (t:F) then h.choose else 0

theorem point_is {q : Pt} {x y z t : Int} (h : Holds q (x:F) (y:F) (z:F) (t:F)) :
    good x y z t = true ∧ point x y z t = q := by
  have e : ∃ q, Holds q (x:F) (y:F) (z:F) (t:F) := ⟨q, h⟩
  refine ⟨by simp [good, e], ?_⟩
  unfold point
  rw [dite_eq_left e]
  exact e.choose_spec.unique h

theorem good_is {x y z t : Int} (h : good x y z t = true) :
    Holds (point x y z t) (x:F) (y:F) (z:F) (t:F) := by
  have e : ∃ q, Holds q (x:F) (y:F) (z:F) (t:F) := by simpa [good] using h
  unfold point
  rw [dite_eq_left e]
  exact e.choose_spec

def add (a b : Int) : Int := (a + b) % (p : Int)
def sub (a b : Int) : Int := (a - b) % (p : Int)
def mul (a b : Int) : Int := (a * b) % (p : Int)
def power (a n : Int) : Int := if n ≤ 0 then 1 else a^n.toNat % (p : Int)

theorem cast_mod (n : Int) : ((n % (p:Int) : Int) : F) = (n : F) := ZMod.intCast_mod n p
theorem cast_add (a b : Int) : ((add a b : Int) : F) = a + b := by
  unfold add; rw [cast_mod]; push_cast; rfl
theorem cast_sub (a b : Int) : ((sub a b : Int) : F) = a - b := by
  unfold sub; rw [cast_mod]; push_cast; rfl
theorem cast_mul (a b : Int) : ((mul a b : Int) : F) = a * b := by
  unfold mul; rw [cast_mod]; push_cast; rfl
theorem cast_power (a : Int) (n : Nat) (hn : 0 < n) : ((power a (n : Int) : Int) : F) = (a:F)^n := by
  unfold power
  rw [ite_eq_right (by omega), cast_mod]; push_cast; simp
theorem cast_d : ((37095705934669439343138083508754565189542113879843219016388785533085940283555 : Int) : F) = d := by
  unfold d; exact_mod_cast rfl
theorem mul_eq (a b a' b' : Int) : mul a b = mul a' b' ↔ (a:F)*b = a'*b' := by
  unfold mul
  have := ZMod.intCast_eq_intCast_iff (a*b) (a'*b') p
  rw [Int.ModEq] at this
  rw [← this]; push_cast; rfl
theorem reduce (n k r : Int) (h : n = (p:Int)*k + r) (h0 : 0 ≤ r) (h1 : r < (p:Int)) :
    n % (p:Int) = r := by
  rw [h, Int.add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt h0 h1

theorem sums {a b c e : Int} (q r : Pt) (s : F) (hs : s ≠ 0)
    (hba : (b:F) - a = 2*s*(q.1.1*r.1.2+q.1.2*r.1.1)) (hab : (b:F) + a = 2*s*(q.1.2*r.1.2+q.1.1*r.1.1))
    (hc : (c:F) = 2*s*(d*q.1.1*r.1.1*q.1.2*r.1.2)) (he : (e:F) = 2*s) :
    good (mul (sub b a) (sub e c)) (mul (add e c) (add b a)) (mul (sub e c) (add e c)) (mul (sub b a) (add b a)) = true
    ∧ point (mul (sub b a) (sub e c)) (mul (add e c) (add b a)) (mul (sub e c) (add e c)) (mul (sub b a) (add b a)) = q + r := by
  apply point_is
  simp only [cast_mul, cast_add, cast_sub]
  exact holds_sum hs hba hab hc he

theorem same_int {a b : Int} (h : ((a % (p:Int) : Int) : F) = ((b % (p:Int) : Int) : F)) :
    a % (p:Int) = b % (p:Int) := by
  have := (ZMod.intCast_eq_intCast_iff _ _ p).1 h
  rwa [Int.ModEq, Int.emod_emod_of_dvd _ (dvd_refl _), Int.emod_emod_of_dvd _ (dvd_refl _)] at this
theorem mul_same (a b a' b' : Int) (h : ((mul a b : Int) : F) = ((mul a' b' : Int) : F)) :
    mul a b = mul a' b' := same_int h
theorem power_same (a : Int) (n : Nat) (hn : 0 < n) (b c : Int) (h : (a:F)^n = b*c) :
    power a n = mul b c := by
  have h' := (cast_power a n hn).trans (h.trans (cast_mul b c).symm)
  unfold power mul at h' ⊢
  rw [ite_eq_right (by omega)] at h' ⊢
  exact same_int h'

theorem no_pole (y : F) : d*(y*y)+1 ≠ 0 := by
  intro hv
  obtain ⟨i, hi⟩ := root_ex
  have hy : y ≠ 0 := by rintro rfl; simp at hv
  apply no_root (i/y)
  field_simp
  linear_combination hi - hv

theorem one_power (u v : F) (hv : v ≠ 0) (n : Nat) (hn : 8*n+4 = p-1) (m : Nat) (hm : m+1 = p-1) :
    (u*v^m)^(n+1) = u*(v*v*v)*(u*((v*v*v)*(v*v*v)*v))^n := by
  have f : v^(8*n+4) = 1 := by rw [hn]; exact ZMod.pow_card_sub_one_eq_one hv
  have w : v^m*v = 1 := by rw [← pow_succ, hm]; exact ZMod.pow_card_sub_one_eq_one hv
  calc (u*v^m)^(n+1) = (u*v^m)^(n+1)*v^(8*n+4) := by rw [f, mul_one]
    _ = u^(n+1)*(v^m*v)^(n+1)*v^(7*n+3) := by
      rw [mul_pow, mul_pow (v^m) v]; ring
    _ = _ := by
      rw [w, one_pow, mul_one, mul_pow u]
      have : (v*v*v)*(v*v*v)*v = v^7 := by ring
      rw [this]; ring

theorem power_is (a n c : Nat) (hn : 0 < n ∧ n < 2^256) (h : pm p 256 a n = c) :
    power a n = c := by
  rw [pm_spec p 256 a n hn.2] at h
  unfold power
  rw [ite_eq_right (by omega), Int.toNat_natCast, ← h]
  push_cast; rfl

theorem two_power : power 2 14474011154664524427946373126085988481658748083205070504932198000989141204987 = 19681161376707505956807079304988542015446066515923890162744021073123829784752 :=
  power_is 2 14474011154664524427946373126085988481658748083205070504932198000989141204987 19681161376707505956807079304988542015446066515923890162744021073123829784752 (by decide) (by decide +kernel)

theorem mul_is_sub (a b x y : Int) : mul a b = sub x y ↔ (a:F)*b = x - y := by
  unfold mul sub
  have := ZMod.intCast_eq_intCast_iff (a*b) (x-y) p
  rw [Int.ModEq] at this
  rw [← this]; push_cast; rfl
theorem mul_zero_is (a b : Int) : mul a b = 0 ↔ (a:F)*b = 0 := by
  have := mul_eq a b 0 0
  simpa [mul] using this
theorem sub_zero_is (a b : Int) : sub a b = 0 ↔ (a:F) - b = 0 := by
  have := mul_is_sub 0 0 a b
  rw [eq_comm, ← show mul 0 0 = 0 by simp [mul], this, eq_comm]
  simp

theorem quotient_root {u v w : F} (h : v*w = 1) (r : F) :
    (r*r = u*w ↔ v*(r*r) = u) ∧ (u*w = 0 ↔ u = 0) := by
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k => ?_, fun k => ?_⟩
  · rw [k]; linear_combination u*h
  · rw [← k]; linear_combination (-(r*r))*h
  · linear_combination v*k - u*h
  · rw [k, zero_mul]

theorem curve : Pia.Crypto.Ed25519.Group.curve := ⟨{
  pt := Pt
  zero := 0
  plus := fun a b => a + b
  neg := fun a => -a
  times := fun n a => n • a
  point := point
  good := good
  fadd := add
  fsub := sub
  fmul := mul
  power := power
  asked := fun _ _ _ _ _ => true
  counted := fun _ _ _ => true
  grouped := fun _ _ _ => true
  always := fun _ _ _ _ _ => rfl
  always_counted := fun _ _ _ => rfl
  always_grouped := fun _ _ _ => rfl
  plus_comm := add_comm
  plus_assoc := add_assoc
  plus_zero := add_zero
  plus_neg := add_neg_cancel
  times_zero := zero_smul Int
  times_one := one_smul Int
  times_add := fun m n g => add_smul m n g
  times_neg := fun n g => by simp
  add_is := fun a b k r ⟨h, h0, h1⟩ => reduce _ k r h h0 h1
  sub_is := fun a b k r ⟨h, h0, h1⟩ => reduce _ k r h h0 h1
  mul_is := fun a b k r ⟨h, h0, h1⟩ => reduce _ k r h h0 h1
  power_zero := fun a => by simp [power]
  power_next := fun a n hn => by
    unfold power mul
    rw [ite_eq_right (by omega)]
    have e : (n+1).toNat = n.toNat + 1 := by omega
    rw [e, pow_succ']
    split
    · have : n.toNat = 0 := by omega
      rw [this]; simp
    · rw [Int.mul_emod a (a^n.toNat % (p:Int)), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod]
  equal := fun x y z t x' y' z' t' ⟨h, h'⟩ => by
    rw [mul_eq, mul_eq]
    exact holds_eq (good_is h) (good_is h')
  none := fun _ => by
    apply point_is
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [zero_x, zero_y]
  sum := fun x y z t x' y' z' t' ⟨h, h'⟩ => by
    obtain ⟨hz, hx, hy, ht⟩ := good_is h
    obtain ⟨hz', hx', hy', ht'⟩ := good_is h'
    apply sums _ _ ((z:F)*z') (mul_ne_zero hz hz') <;>
      simp only [cast_mul, cast_add, cast_sub, cast_d] <;> (try first | rw [hx, hy, hx', hy'] | rw [ht, ht']) <;> ring
  sum_kept := fun x y z t x' y' z' t' ⟨h, h'⟩ => by
    obtain ⟨hz, hx, hy, ht⟩ := good_is h
    obtain ⟨hz', hx', hy', ht'⟩ := good_is h'
    apply sums _ _ ((z:F)*z') (mul_ne_zero hz hz') <;>
      simp only [cast_mul, cast_add, cast_sub, cast_d] <;> (try first | rw [hx, hy, hx', hy'] | rw [ht, ht']) <;> ring
  less_kept := fun x y z t x' y' z' t' ⟨h, h'⟩ => by
    obtain ⟨hz, hx, hy, ht⟩ := good_is h
    obtain ⟨hz', hx', hy', ht'⟩ := good_is h'
    apply point_is
    simp only [cast_mul, cast_add, cast_sub, cast_d]
    have k := holds_sum (q := point x y z t) (r := -point x' y' z' t') (s := (z:F)*z')
      (a := ((y:F)-x)*(y'+x')) (b := ((y:F)+x)*(y'-x')) (c := -((t:F)*((t'+t')*d)))
      (e := (z:F)*(z'+z')) (mul_ne_zero hz hz')
      (by rw [neg_x, neg_y, hx, hy, hx', hy']; ring) (by rw [neg_x, neg_y, hx, hy, hx', hy']; ring)
      (by rw [neg_x, neg_y, ht, ht']; ring) (by ring)
    rw [sub_neg_eq_add, ← sub_eq_add_neg ((z:F)*(z'+z'))] at k
    exact k
  double := fun x y z t h => by
    apply point_is
    simp only [cast_mul, cast_add, cast_sub]
    exact holds_double (good_is h)
  on_curve := fun x y h => by
    rw [mul_eq] at h
    obtain ⟨q, hq⟩ := holds_root (x := (x:F)) (y := (y:F)) (n := 57896044618658097711785492504343953926634992332820282019728792003956564819947) (by decide +kernel) (by
      have c := cast_power (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) 57896044618658097711785492504343953926634992332820282019728792003956564819947 (by decide)
      simp only [cast_mul, cast_add, cast_sub, cast_d, Int.cast_one] at h c
      rw [h, ← c]; rfl)
    apply (point_is (q := q) ?_).1
    simpa [cast_mul] using hq
  from_equation := fun x y h => by
    have c := congrArg (fun n : Int => (n : F)) h
    simp only [cast_mul, cast_add, cast_sub, cast_d, Int.cast_one] at c
    apply (point_is (q := ⟨((x:F), (y:F)), ?_⟩) ?_).1
    · show On d (x:F) (y:F)
      unfold On
      linear_combination c
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cast_mul]
  one_power := fun y => by
    apply power_same _ 7237005577332262213973186563042994240829374041602535252466099000494570602494 (by decide)
    have k := one_power ((y:F)*y-1) (d*(y*y)+1) (no_pole y) 7237005577332262213973186563042994240829374041602535252466099000494570602493 (by decide +kernel) 57896044618658097711785492504343953926634992332820282019728792003956564819947
      (by decide +kernel)
    have c := cast_power (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) 57896044618658097711785492504343953926634992332820282019728792003956564819947 (by decide)
    have e := cast_power (mul (sub (mul y y) 1) (mul (mul (mul (mul (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1)) (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1)) (mul (mul (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1)) (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1))) (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1))) 7237005577332262213973186563042994240829374041602535252466099000494570602493 (by decide)
    simp only [cast_mul, cast_add, cast_sub, cast_d, Int.cast_one] at c e ⊢
    refine Eq.trans ?_ (k.trans ?_)
    · rw [← c]; rfl
    · rw [← e]; rfl
  no_quotient := fun y r => by
    have c := cast_power (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) 57896044618658097711785492504343953926634992332820282019728792003956564819947 (by decide)
    have w : (d*((y:F)*y)+1)*(d*((y:F)*y)+1)^57896044618658097711785492504343953926634992332820282019728792003956564819947 = 1 := by
      rw [← pow_succ']
      exact ZMod.pow_card_sub_one_eq_one (no_pole y)
    simp only [cast_mul, cast_add, cast_d, Int.cast_one] at c
    have nz := no_pole (y:F)
    constructor
    · rw [mul_eq, mul_is_sub, show ((power (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) 57896044618658097711785492504343953926634992332820282019728792003956564819947 : Int) : F) = _ from c]
      simp only [cast_mul, cast_add, cast_sub, cast_d, Int.cast_one]
      exact (quotient_root w _).1
    · rw [mul_zero_is, sub_zero_is, show ((power (add (mul 37095705934669439343138083508754565189542113879843219016388785533085940283555 (mul y y)) 1) 57896044618658097711785492504343953926634992332820282019728792003956564819947 : Int) : F) = _ from c]
      simp only [cast_mul, cast_sub, Int.cast_one]
      exact (quotient_root w 0).2
  root_of_minus_one := fun _ => two_power
}, rfl, rfl, rfl⟩

end GroupProofs
