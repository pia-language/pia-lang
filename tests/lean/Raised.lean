/-
When a goal asks what the code says (Values.pia, Asked.pia and Raised.pia in
tools/pia-check, ADR 0122, amendment 1).

`Values.pia` marks the values of a function whose terms are known to be right,
one operation at a time, and `Raised.pia` holds a goal's question to them. Here
the code is a list of steps, each of which gives a value from those before it,
and its values are whole numbers and truths. A term counts in a bit vector, and
is right when the number it stands for, read with its sign, is the value. A
buffer's length is a value here too, which a slice makes by a difference.

`marked_sound` says that there is a way to read the constants under which every
marked value's term is right, and `met_sound` that the claim of a goal that is
met holds when its question has no answer. `image_sound` is the rule of
`Asked.pia` for what a call asks for, `said_sound` and `old_sound` those for what
a function's own `ensures` or `assert` does, `kept_sound` and `lowered_ends` those for
what a loop keeps, and the second for what a recursive call does too.
`every_right` and `some_right` are that of a quantifier over one variable,
`guard_right` that of what one says first (`Always.pia`), `first_right` that of
what a claim does, and
`needed_sound` that of `Needed.pia` for the right side of an `&&`, `||` or `==>`.
`room_needed` is #2078, a product that its term has no room for, `left_needed`
#2086, a shift past its width, and `own_needed` two values of one name.
-/
namespace Pia.Raised

/-- x stands for n, a number of b bits. -/
def Right {w : Nat} (x : BitVec w) (n : Int) (b : Nat) : Prop := x.toInt = n ∧ n.natAbs < 2 ^ b

theorem wider {w b c : Nat} {x : BitVec w} {n : Int} (h : Right x n b) (hc : b ≤ c) : Right x n c :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide) hc)⟩

/-- A number with room to spare is not changed by the sort's modulus. -/
theorem kept {w b : Nat} {n : Int} (h : n.natAbs < 2 ^ b) (hb : b < w) : n.bmod (2 ^ w) = n := by
  have h1 : 2 ^ b ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le <;> rw [h2] <;> omega

theorem sum_right {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (ha : a < s) (hb : b < s) (hs : s < w) : Right (x + y) (m + n) s := by
  have h1 := (wider hx (show a ≤ s - 1 by omega)).2
  have h2 := (wider hy (show b ≤ s - 1 by omega)).2
  have h3 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h4 : (m + n).natAbs < 2 ^ s := by omega
  exact ⟨by rw [BitVec.toInt_add, hx.1, hy.1, kept h4 hs], h4⟩

theorem minus_right {w b : Nat} {y : BitVec w} {n : Int} (hy : Right y n b) (hs : b < w) : Right (-y) (-n) b := by
  have h : (-n).natAbs < 2 ^ b := by have := hy.2; omega
  exact ⟨by rw [BitVec.toInt_neg, hy.1, kept h hs], h⟩

/-- piac writes a - b as a + (-b). -/
theorem less_right {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (ha : a < s) (hb : b < s) (hs : s < w) : Right (x + -y) (m - n) s := by
  have := sum_right hx (minus_right hy (by omega)) ha hb hs
  rwa [← Int.sub_eq_add_neg] at this

theorem product_right {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (hs : a + b ≤ s) (hw : s < w) : Right (x * y) (m * n) s := by
  have h : (m * n).natAbs < 2 ^ s := by
    rw [Int.natAbs_mul]
    have h1 : m.natAbs * n.natAbs < 2 ^ a * 2 ^ b :=
      Nat.mul_lt_mul_of_lt_of_le hx.2 (Nat.le_of_lt hy.2) (Nat.two_pow_pos b)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hs)
  exact ⟨by rw [BitVec.toInt_mul, hx.1, hy.1, kept h hw], h⟩

/-- `pushed` in Forms.pia: a goal may read a product as that of the whole numbers where
both factors are at most 2 ^ k from 0, and as the number the product is elsewhere. -/
theorem near_right {w k : Nat} {x y : BitVec w} (room : 2 * k + 1 < w) (near : Prop) [Decidable near]
    (small : near → x.toInt.natAbs ≤ 2 ^ k ∧ y.toInt.natAbs ≤ 2 ^ k) :
    (if near then x.toInt * y.toInt else (x * y).toInt) = (x * y).toInt := by
  by_cases h : near
  · rw [if_pos h, BitVec.toInt_mul]
    refine (kept (b := 2 * k + 1) ?_ room).symm
    have h1 : x.toInt.natAbs * y.toInt.natAbs ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul (small h).1 (small h).2
    have h2 : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := Nat.pow_succ'
    have h4 : 0 < 2 ^ (2 * k) := Nat.two_pow_pos (2 * k)
    rw [Int.natAbs_mul]
    omega
  · rw [if_neg h]

/-- By 0 SMT-LIB has another quotient than Lean, and the code none at all. -/
theorem quotient_right {w a s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : y.toInt = n)
    (_h0 : n ≠ 0) (hs : a ≤ s) (hw : a < w) : Right (x.sdiv y) (m.tdiv n) s := by
  have h : (m.tdiv n).natAbs < 2 ^ a := by
    rw [Int.natAbs_tdiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx.2
  exact wider ⟨by rw [BitVec.toInt_sdiv, hx.1, hy, kept h hw], h⟩ hs

theorem remainder_right {w a s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : y.toInt = n)
    (hs : a ≤ s) : Right (x.srem y) (m.tmod n) s := by
  have h : (m.tmod n).natAbs < 2 ^ a := by
    rw [Int.natAbs_tmod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx.2
  exact wider ⟨by rw [BitVec.toInt_srem, hx.1, hy], h⟩ hs

/-- What is left is less than what it is divided by, unless that is 0, when the
whole is left. -/
theorem remainder_less {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (h0 : n ≠ 0) (hs : b ≤ s) : Right (x.srem y) (m.tmod n) s := by
  have h : (m.tmod n).natAbs < 2 ^ b := by
    rw [Int.natAbs_tmod]
    exact Nat.lt_trans (Nat.mod_lt _ (Int.natAbs_pos.mpr h0)) hy.2
  exact wider ⟨by rw [BitVec.toInt_srem, hx.1, hy.1], h⟩ hs

/-- By 0 it is not: nothing of 1 is less than 0. -/
theorem nonzero_needed : ¬ (((1 : Int).tmod 0).natAbs < 2 ^ 0) := by decide

/-- A number's bits, sign and all, are those of its term, cut to s. -/
theorem bits_right {w a s : Nat} {x : BitVec w} {m : Int} (hx : Right x m a) (ha : a < s) (hs : s ≤ w) :
    x = (BitVec.ofInt s m).signExtend w := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hs, BitVec.toInt_ofInt, kept hx.2 ha, hx.1]

theorem cut_right {w s : Nat} (z : BitVec s) (hs : s ≤ w) : Right (z.signExtend w) z.toInt s := by
  refine ⟨BitVec.toInt_signExtend_of_le hs, ?_⟩
  have h1 := BitVec.two_mul_toInt_lt (x := z)
  have h2 := BitVec.le_two_mul_toInt (x := z)
  have h3 : 0 < 2 ^ s := Nat.two_pow_pos s
  have h4 : ((2 ^ s : Nat) : Int) = 2 ^ s := Int.natCast_pow 2 s
  omega

/-- The bits of a float are a number that is not below 0. Its term has zeros
before them, one at the least, and is that number. -/
theorem filled_right {k v : Nat} (x : BitVec v) (hk : 0 < k) :
    Right ((0#k ++ x : BitVec (k + v))) (x.toNat : Int) v := by
  have h1 := x.isLt
  have h2 : (0#k ++ x : BitVec (k + v)).toNat = x.toNat := by simp [BitVec.toNat_append]
  have h3 : 2 ^ (v + 1) ≤ 2 ^ (k + v) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (v + 1) = 2 * 2 ^ v := by rw [Nat.pow_succ]; omega
  refine ⟨?_, by simpa using h1⟩
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), h2]

/-- The code takes the bits that both numbers have, and either, and one only, of
their two's complements, and any count of bits that has room for them says the
same. -/
theorem and_right {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (ha : a < s) (hb : b < s) (hs : s < w) :
    Right (x &&& y) (BitVec.ofInt s m &&& BitVec.ofInt s n).toInt s := by
  rw [bits_right hx ha (by omega), bits_right hy hb (by omega), ← BitVec.signExtend_and]
  exact cut_right _ (by omega)

theorem or_right {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (ha : a < s) (hb : b < s) (hs : s < w) :
    Right (x ||| y) (BitVec.ofInt s m ||| BitVec.ofInt s n).toInt s := by
  rw [bits_right hx ha (by omega), bits_right hy hb (by omega), ← BitVec.signExtend_or]
  exact cut_right _ (by omega)

theorem xor_right {w a b s : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (ha : a < s) (hb : b < s) (hs : s < w) :
    Right (x ^^^ y) (BitVec.ofInt s m ^^^ BitVec.ofInt s n).toInt s := by
  rw [bits_right hx ha (by omega), bits_right hy hb (by omega), ← BitVec.signExtend_xor]
  exact cut_right _ (by omega)

/-- What a term says that stands for a number that is not below 0. -/
theorem count_right {w k : Nat} {y : BitVec w} (hy : y.toInt = k) : y.toNat = k := by
  have h := BitVec.toInt_eq_toNat_cond y
  have := y.isLt
  split at h <;> omega

/-- A shift by less than 0 has no meaning in the code. -/
theorem right_right {w a k s : Nat} {x y : BitVec w} {m : Int} (hx : Right x m a) (hy : y.toInt = k)
    (hs : a ≤ s) : Right (x.sshiftRight' y) (m / 2 ^ k) s := by
  have h : (m / 2 ^ k).natAbs < 2 ^ a := by
    have h1 := hx.2
    have h2 : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
    have h3 : m / 2 ^ k * 2 ^ k ≤ m := Int.ediv_mul_le _ (by omega)
    have h4 : m < (m / 2 ^ k + 1) * 2 ^ k := Int.lt_ediv_add_one_mul_self _ h2
    generalize m / 2 ^ k = q at *
    by_cases hq : 0 ≤ q
    · have : q * 1 ≤ q * 2 ^ k := Int.mul_le_mul_of_nonneg_left (by omega) hq
      omega
    · have : (q + 1) * 2 ^ k ≤ (q + 1) * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      omega
  refine wider ⟨?_, h⟩ hs
  rw [BitVec.sshiftRight', count_right hy, BitVec.toInt_sshiftRight, hx.1, Int.shiftRight_eq_div_pow]
  simp

/-- A shift to the left by a number that is known needs a term with room for so
many bits more. -/
theorem left_right {w a k s : Nat} {x y : BitVec w} {m : Int} (hx : Right x m a) (hy : y.toInt = k)
    (hs : a + k ≤ s) (hw : s < w) : Right (x <<< y) (m * 2 ^ k) s := by
  have h : (m * 2 ^ k).natAbs < 2 ^ s := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have h1 : m.natAbs * 2 ^ k < 2 ^ a * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx.2 (Nat.two_pow_pos k)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hs)
  refine ⟨?_, h⟩
  have e : x <<< y = BitVec.ofInt w (m * 2 ^ k) := by
    rw [BitVec.shiftLeft_eq', count_right hy, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, ← hx.1, BitVec.ofInt_toInt]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
    have h2 : (2 : Int) ^ k % 2 ^ w = ((2 ^ k % 2 ^ w : Nat) : Int) := by simp
    rw [h2, Int.toNat_natCast]
  rw [e, BitVec.toInt_ofInt, kept h hw]

/-- So has one by a number that is not known, but is below 2 to the power of j,
or below 64 where a goal of its own says so: `furthest` of Values.pia is the
greatest that such a number is. -/
theorem left_within {w a k j s : Nat} {x y : BitVec w} {m : Int} (hx : Right x m a) (hy : y.toInt = k)
    (hk : k ≤ j) (hs : a + j ≤ s) (hw : s < w) : Right (x <<< y) (m * 2 ^ k) s :=
  left_right hx hy (by omega) hw

theorem furthest_size {w j : Nat} {y : BitVec w} {k : Nat} (hy : Right y k j) : k ≤ 2 ^ j - 1 := by
  have := hy.2
  simp at this
  omega

/-- `kept_in` of Values.pia. A claim may shift by less than 0 or by too much,
where the code has no number for it. The term is then what a function that
nothing is known of gives, and as a goal holds whatever that function is, it
holds for one that gives whatever number `n` the claim has there. -/
theorem kept_in_right {w s : Nat} {t : BitVec w} {inside : Prop} [Decidable inside] {m n : Int}
    (hs : s < w) (hn : n.natAbs < 2 ^ s) (ht : inside → Right t m s) :
    ∃ e : BitVec w, Right (if inside then t else e) (if inside then m else n) s := by
  refine ⟨BitVec.ofInt w n, ?_⟩
  by_cases h : inside
  · simpa [h] using ht h
  · simp only [h, ite_false]
    exact ⟨by rw [BitVec.toInt_ofInt, kept hn hs], hn⟩

/-- What an operation gives may be of its type's size, which can be less than
its operands' sizes say, where a goal of its own says that it is in its type,
a sum and a loop's variable made a number alike. Its term is the same, so it still has to have room for them. -/
theorem in_type_right {w a b : Nat} {x : BitVec w} {m : Int} (hx : Right x m a)
    (hl : -2 ^ b < m) (hh : m < 2 ^ b) : Right x m b := by
  refine ⟨hx.1, ?_⟩
  have : ((m.natAbs : Nat) : Int) < ((2 ^ b : Nat) : Int) := by
    push_cast
    omega
  exact Int.ofNat_lt.mp this

/-- #2086: past the width a term says 0, and the code's number is not. -/
theorem left_needed : ∃ x y : BitVec 68, x.toInt = 1 ∧ y.toInt = 68 ∧ (x <<< y).toInt = 0 := ⟨1, 68, by decide, by decide, by decide⟩

theorem same_right {w a b : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b) :
    x = y ↔ m = n := by
  rw [← hx.1, ← hy.1]; exact BitVec.toInt_inj.symm

theorem below_right {w a b : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b) :
    x.slt y = true ↔ m < n := by
  rw [BitVec.slt_iff_toInt_lt, hx.1, hy.1]

theorem up_to_right {w a b : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b) :
    x.sle y = true ↔ m ≤ n := by
  rw [BitVec.sle_iff_toInt_le, hx.1, hy.1]

/-- `room` in Values.pia: a number of n digits is below 10 ^ n. -/
theorem room_enough (n : Nat) : 10 ^ n ≤ 2 ^ ((10 * n + 2) / 3) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    have := room_enough n
    have h : (10 * (n + 3) + 2) / 3 = (10 * n + 2) / 3 + 10 := by omega
    rw [h, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul this (by decide)

/-- #2078: 2 ^ 44 three times has a product that 132 bits take for 0. -/
theorem room_needed : ∃ x : BitVec 132, x.toInt = 2 ^ 44 ∧ x * x * x = 0 ∧ x.toInt * x.toInt * x.toInt ≠ 0 :=
  ⟨BitVec.ofNat 132 (2 ^ 44), by decide, by decide, by decide⟩

/-! ### Values, one step at a time -/

/-- What a value is, or what a term stands for: a number or a truth. -/
inductive Val where
  | num : Int → Val
  | truth : Bool → Val
deriving DecidableEq

/-- A step gives a value a name of its own, or works it out from others. -/
inductive Step where
  | fresh : Step
  | made : (f : List Val → Val) → (args : List Nat) → Step
  | picked : (cond yes no : Nat) → Step

/-- What the term of a value is: a constant, or an operator over the terms of
values. A term that is not over them is one that no rule marks. -/
inductive Term where
  | const : Nat → Term
  | over : (f : List Val → Val) → List Term → Term
  | ite : Term → Term → Term → Term

/-- What a term stands for when each constant c is `r c`. -/
def Term.read (r : Nat → Val) : Term → Val
  | .const c => r c
  | .over f args => f (args.map (Term.read r))
  | .ite c x y => if c.read r = .truth true then x.read r else y.read r

/-- `joint` in Values.pia: where both branches have one term, the choice between
them is that term. -/
theorem joint_right (r : Nat → Val) (c x : Term) : (Term.ite c x x).read r = x.read r := by
  simp [Term.read]

/-- `env` is what the values are when the code has run: a value that a step works
out is what it gives. Of an `if`, only what the branch it took yields is there. -/
def Ran (code : Nat → Step) (env : Nat → Val) : Prop :=
  ∀ v, match code v with
    | .fresh => True
    | .made f args => env v = f (args.map env)
    | .picked c x y => env v = if env c = .truth true then env x else env y

/-- `stands` in Values.pia. `rank` is the order in which the values are there: an
`if` gives its result after its branches. -/
def Stands (code : Nat → Step) (term : Nat → Term) (mark : Nat → Bool) (own : Nat → Nat) (rank : Nat → Nat) (v : Nat) : Prop :=
  match code v with
    | .fresh => ∃ c, term v = .const c ∧ own c = v
    | .made f args => term v = .over f (args.map term) ∧ ∀ a ∈ args, mark a = true ∧ rank a < rank v
    | .picked c x y => term v = .ite (term c) (term x) (term y) ∧
        ∀ a ∈ [c, x, y], mark a = true ∧ rank a < rank v

/-- Every marked value's term stands for what it is, with each constant read as
the value whose name it is. -/
theorem marked_sound {code : Nat → Step} {term : Nat → Term} {mark : Nat → Bool} {own rank : Nat → Nat}
    {env : Nat → Val} (ran : Ran code env) (steady : ∀ v, mark v = true → Stands code term mark own rank v) :
    ∀ v, mark v = true → (term v).read (fun c => env (own c)) = env v := by
  have all : ∀ n v, rank v < n → mark v = true → (term v).read (fun c => env (own c)) = env v := by
    intro n
    induction n with
    | zero => intro v h; omega
    | succ n ih =>
      intro v hv hm
      have hs := steady v hm
      have hr := ran v
      unfold Stands at hs
      cases hc : code v with
      | fresh =>
        rw [hc] at hs
        obtain ⟨c, ht, ho⟩ := hs
        rw [ht, Term.read, ho]
      | made f args =>
        rw [hc] at hs hr
        obtain ⟨ht, ha⟩ := hs
        rw [ht, Term.read, hr]
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro a h
        exact ih a (by have := (ha a h).2; omega) (ha a h).1
      | picked c x y =>
        rw [hc] at hs hr
        obtain ⟨ht, ha⟩ := hs
        have go : ∀ a ∈ [c, x, y], (term a).read (fun c => env (own c)) = env a := fun a h =>
          ih a (by have := (ha a h).2; omega) (ha a h).1
        rw [ht, Term.read, hr, go c (by simp), go x (by simp), go y (by simp)]
  intro v
  exact all (rank v + 1) v (by omega)

/-- Two values that are not the same may have one name only when `own` does not
say whose it is: no reading of the name is right for both. -/
theorem own_needed : ∃ (env : Nat → Val) (term : Nat → Term), term 0 = .const 0 ∧ term 1 = .const 0 ∧
    ∀ r : Nat → Val, ¬((term 0).read r = env 0 ∧ (term 1).read r = env 1) :=
  ⟨fun v => .num v, fun _ => .const 0, rfl, rfl, by
    intro r ⟨h0, h1⟩
    simp only [Term.read] at h0 h1
    rw [h0] at h1
    simp at h1⟩

/-! ### What a call asks for -/

/-- `image` in Asked.pia: term w says value v of the code of a function that is
called, with the term `actual p` in the place of each parameter p. A step's
operands are said one by one, so a value may be said in two ways. -/
inductive Says (code : Nat → Step) (param : Nat → Prop) (actual : Nat → Term) : Nat → Term → Prop where
  | arg {p : Nat} : param p → Says code param actual p (actual p)
  | made {v : Nat} {f : List Val → Val} {args : List Nat} {ts : List Term} : code v = .made f args →
      (len : ts.length = args.length) → (∀ i (h : i < args.length), Says code param actual args[i] (ts[i]'(len ▸ h))) →
      Says code param actual v (.over f ts)

/-- Such a term stands for what the value is when the function runs with those
arguments. So a goal that says it of the operand of a `requires` asks that the
function's precondition holds at the call. -/
theorem image_sound {code : Nat → Step} {param : Nat → Prop} {actual : Nat → Term} {env : Nat → Val} {r : Nat → Val}
    (ran : Ran code env) (args : ∀ p, param p → (actual p).read r = env p) {v : Nat} {w : Term}
    (h : Says code param actual v w) : w.read r = env v := by
  induction h with
  | arg hp => exact args _ hp
  | @made v f vs ts hc len _ ih =>
    have hr := ran v
    rw [hc] at hr
    rw [Term.read, hr]
    congr 1
    apply List.ext_getElem (by simp [len])
    intro i h1 h2
    simp only [List.getElem_map]
    exact ih i (by simpa using h2)

/-- The argument has to be that of the parameter's own place. -/
theorem place_needed : ∃ (actual : Nat → Term) (env r : Nat → Val),
    (∀ p, p < 2 → (actual p).read r = env (1 - p)) ∧ (actual 0).read r ≠ env 0 :=
  ⟨fun p => .const p, fun p => .num (1 - p), fun p => .num p, by
    intro p hp
    simp only [Term.read]
    congr 1
    omega, by simp [Term.read]⟩

/-- `says` in Asked.pia: in a function's own code each value that is marked
stands for itself, and the others are read from what gives them. So a goal that
says it of the operand of an `ensures` or an `assert` asks for its claim. -/
theorem said_sound {code : Nat → Step} {marked : Nat → Prop} {term : Nat → Term} {env : Nat → Val} {r : Nat → Val}
    (ran : Ran code env) (right : ∀ v, marked v → (term v).read r = env v) {v : Nat} {w : Term}
    (h : Says code marked term v w) : w.read r = env v :=
  image_sound ran right h

/-- `on_entry` in Asked.pia: what `old` is of is read in the state that the
function was called in, where only a parameter is what it is here. `was` is what
the same code gives there. -/
theorem old_sound {code : Nat → Step} {param marked : Nat → Prop} {term : Nat → Term} {env was : Nat → Val} {r : Nat → Val}
    (ran : Ran code was) (right : ∀ v, marked v → (term v).read r = env v) (same : ∀ p, param p → was p = env p) {v : Nat} {w : Term}
    (h : Says code (fun p => param p ∧ marked p) term v w) : w.read r = was v :=
  image_sound ran (fun p hp => (right p hp.2).trans (same p hp.1).symm) h

/-- A value that is marked here may be another there. -/
theorem entry_needed : ∃ (term : Nat → Term) (env was r : Nat → Val),
    (∀ v, (term v).read r = env v) ∧ (term 0).read r ≠ was 0 :=
  ⟨fun v => .const v, fun _ => .num 1, fun _ => .num 0, fun _ => .num 1, fun _ => by simp [Term.read], by simp [Term.read]⟩

/-- `summed` in Asked.pia: a sum that stops at the most, u, its type has. -/
theorem summed_right {w a b s : Nat} {x y z : BitVec w} {m n u : Int} (hx : Right x m a) (hy : Right y n b) (hz : z.toInt = u)
    (h0 : 0 ≤ m) (h1 : 0 ≤ n) (hu : 0 ≤ u) (ha : a < s) (hb : b < s) (hs : s < w) :
    Right (if z.slt (x + y) then z else x + y) (min (m + n) u) s := by
  have h := sum_right hx hy ha hb hs
  have hl : z.slt (x + y) = decide (u < m + n) := by
    rw [BitVec.slt_eq_decide, hz, h.1]
  have h2 := h.2
  rw [hl]
  by_cases hc : u < m + n
  · simp only [hc, decide_true, ite_true]
    refine ⟨by rw [hz]; omega, by omega⟩
  · simp only [hc, decide_false]
    refine ⟨by simp only [Bool.false_eq_true, ite_false]; rw [h.1]; omega, by omega⟩

/-- `stops` in Values.pia: so such a sum is no greater than its type's most, u, is,
whatever the two are. -/
theorem stopped_right {w a b s e : Nat} {x y z : BitVec w} {m n u : Int} (hx : Right x m a) (hy : Right y n b) (hz : z.toInt = u)
    (h0 : 0 ≤ m) (h1 : 0 ≤ n) (hu : 0 ≤ u) (ha : a < s) (hb : b < s) (hs : s < w) (he : u.natAbs < 2 ^ e) :
    Right (if z.slt (x + y) then z else x + y) (min (m + n) u) e :=
  ⟨(summed_right hx hy hz h0 h1 hu ha hb hs).1, by omega⟩

/-- `stopped` in Values.pia: a number z that stops at both ends of its type, lo
and hi, is in the type whatever it is. -/
theorem clamped_right {w a e : Nat} {x y z : BitVec w} {lo hi n : Int} (hz : Right z n a) (hl : x.toInt = lo) (hh : y.toInt = hi)
    (ho : lo ≤ hi) (h0 : lo.natAbs < 2 ^ e) (h1 : hi.natAbs < 2 ^ e) :
    Right (if z.slt x then x else if y.slt z then y else z) (max lo (min n hi)) e := by
  have h2 : z.slt x = decide (n < lo) := by rw [BitVec.slt_eq_decide, hz.1, hl]
  have h3 : y.slt z = decide (hi < n) := by rw [BitVec.slt_eq_decide, hz.1, hh]
  rw [h2, h3]
  by_cases hc : n < lo
  · simp only [hc, decide_true, ite_true]
    exact ⟨by rw [hl]; omega, by omega⟩
  · by_cases hd : hi < n
    · simp only [hc, hd, decide_false, decide_true, ite_true]
      exact ⟨by simp only [Bool.false_eq_true, ite_false]; rw [hh]; omega, by omega⟩
    · simp only [hc, hd, decide_false]
      exact ⟨by simp only [Bool.false_eq_true, ite_false]; rw [hz.1]; omega, by omega⟩

/-- Taking whole turns of 2 ^ w off a number leaves what is left of it after turns
of 2 ^ e, a part of those. -/
theorem turns_same {w e : Nat} (h : e ≤ w) (n : Int) : Int.bmod n (2 ^ w) % 2 ^ e = n % 2 ^ e := by
  obtain ⟨k, hk⟩ : ∃ k, Int.bmod n (2 ^ w) = n + (2 ^ w : Int) * k := by
    have d := Int.emod_add_mul_ediv n ((2 ^ w : Nat) : Int)
    have p : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by push_cast; rfl
    rw [p] at d
    rw [Int.bmod_def, p]
    split
    · exact ⟨-(n / 2 ^ w), by rw [Int.mul_neg]; omega⟩
    · exact ⟨-(n / 2 ^ w) - 1, by rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega⟩
  have split : (2 : Int) ^ w = 2 ^ e * 2 ^ (w - e) := by rw [← Int.pow_add]; congr 1; omega
  rw [hk, split, Int.mul_assoc, Int.add_mul_emod_self_left]

/-- `turned` in Values.pia: what is left of a number z that goes round its type,
whose least number is lo and which has 2 ^ e of them. piac takes the least number
off first and puts it back after. -/
theorem turned_right {w a e : Nat} {z o m : BitVec w} {n lo : Int} (hz : Right z n a) (ho : o.toInt = lo)
    (low : -2 ^ e < lo) (sign : lo ≤ 0) (hm : m.toInt = 2 ^ e) :
    Right (o + (z + -o).smod m) (lo + (n - lo) % 2 ^ e) e := by
  have pos : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
  have h1 := Int.emod_nonneg (n - lo) (Int.ne_of_gt pos)
  have h2 := Int.emod_lt_of_pos (n - lo) pos
  have cast : ((2 ^ e : Nat) : Int) = (2 : Int) ^ e := by push_cast; rfl
  have whole : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by push_cast; rfl
  have room := BitVec.two_mul_toInt_lt (x := m)
  rw [hm] at room
  have le : e ≤ w := by
    apply Nat.le_of_not_lt
    intro over
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt over)
    omega
  have small : (lo + (n - lo) % 2 ^ e).natAbs < 2 ^ e := by omega
  refine ⟨?_, small⟩
  rw [← BitVec.sub_eq_add_neg, BitVec.toInt_add, BitVec.toInt_smod, BitVec.toInt_sub, hz.1, ho, hm,
    Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos), turns_same le]
  apply Int.bmod_eq_of_le <;> omega

/-- `unturned` in Values.pia: a sum of two numbers of a type whose least is 0,
which has 2 ^ e of them, is what it is without going round where it is less than
that. -/
theorem unturned_right {w a b s e : Nat} {x y : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (h0 : 0 ≤ m) (h1 : 0 ≤ n) (ha : a < s) (hb : b < s) (hs : s < w) (he : s ≤ e) :
    Right (x + y) ((m + n).emod (2 ^ e)) s := by
  have h := sum_right hx hy ha hb hs
  have h2 : (2 : Nat) ^ s ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have h3 : ((2 ^ e : Nat) : Int) = (2 : Int) ^ e := by push_cast; rfl
  have h4 : (m + n).emod (2 ^ e) = m + n := Int.emod_eq_of_lt (by omega) (by have := h.2; omega)
  rw [h4]; exact h

/-- Where one of the two is 0 the sum is the other, however great that is. -/
theorem unturned_none {w a b e : Nat} {x y : BitVec w} {n : Int} (hx : x.toInt = 0) (hy : Right y n b)
    (h0 : 0 ≤ n) (he : n < 2 ^ e) : Right (x + y) ((0 + n).emod (2 ^ e)) b := by
  have o0 : x = 0 := BitVec.eq_of_toInt_eq (by simpa using hx)
  have h4 : (0 + n).emod (2 ^ e) = n := by rw [Int.zero_add]; exact Int.emod_eq_of_lt h0 he
  rw [h4, o0]; simpa using hy

/-- `ended` in Values.pia: where a slice starts and how long it is add up to where
it ends, which an index's type has, so that sum does not go round either. -/
theorem ended_right {w a b c s e : Nat} {x y : BitVec w} {m n hi : Int} (hx : Right x m a) (hy : Right y n b)
    (ha : a < s) (hb : b < s) (hs : s < w) (long : n = hi - m) (h0 : 0 ≤ hi) (top : hi.natAbs < 2 ^ c) (he : c ≤ e) :
    Right (x + y) ((m + n).emod (2 ^ e)) c := by
  have h := sum_right hx hy ha hb hs
  have h1 : m + n = hi := by omega
  have h2 : (2 : Nat) ^ c ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have h3 : ((2 ^ e : Nat) : Int) = (2 : Int) ^ e := by push_cast; rfl
  have h4 : hi.emod (2 ^ e) = hi := Int.emod_eq_of_lt h0 (by omega)
  rw [h1] at h ⊢
  rw [h4]; exact ⟨h.1, top⟩

/-- `number_size` in Values.pia goes by a number's digits: one of 20 that starts
with 10 to 17 is below 2 to the 64, so its size is 65. -/
theorem long_size {d m : Nat} (h0 : d ≤ 17) (h1 : m < (d + 1) * 10 ^ 18) : m < 2 ^ 64 := by
  have h : (d + 1) * 10 ^ 18 ≤ 18 * 10 ^ 18 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- One that starts with 18 may be longer. -/
theorem long_needed : ∃ m : Nat, m < (18 + 1) * 10 ^ 18 ∧ ¬m < 2 ^ 64 := ⟨2 ^ 64, by decide, by decide⟩

/-- The count has to be the type's own: a `u8` that goes round at 128 gives
another number. -/
theorem count_needed : (200 : Int).emod (2 ^ 8) ≠ (200 : Int).emod (2 ^ 7) := by decide

/-- `floored` in Asked.pia: piac may write 0 for where a sum is below 0, which one
of numbers that are not never is. -/
theorem floored_right {w a b s : Nat} {x y z t : BitVec w} {m n : Int} (hx : Right x m a) (hy : Right y n b)
    (h0 : 0 ≤ m) (h1 : 0 ≤ n) (ha : a < s) (hb : b < s) (hs : s < w) (hz : z.toInt = 0) :
    (if (x + y).slt z then z else t) = t := by
  have h := sum_right hx hy ha hb hs
  have hl : (x + y).slt z = false := by
    rw [BitVec.slt_eq_decide, hz, h.1]; exact decide_eq_false (by omega)
  simp [hl]

/-- `opened` in Forms.pia: what Z3's `bv2int` gives has no sign, so 2 to the number
of bits is taken off where the sign is set. What is left is the whole number. -/
theorem opened_right {w a : Nat} {x z : BitVec w} {m : Int} (hx : Right x m a) (hz : z.toInt = 0) :
    (x.toNat : Int) - (if x.slt z then (2 : Int) ^ w else 0) = m := by
  have hl : x.slt z = decide (x.toInt < 0) := by rw [BitVec.slt_eq_decide, hz]
  have h := hx.1
  have ht := BitVec.toInt_eq_toNat_cond x
  have hn := x.isLt
  have hp : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by push_cast; rfl
  rw [hl, ← h]
  by_cases hc : x.toInt < 0
  · simp only [hc, decide_true, ite_true]
    rw [ht] at hc ⊢
    split at hc <;> split <;> omega
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    rw [ht] at hc ⊢
    split at hc <;> split <;> omega

/-- `is_nought` in Forms.pia: a real division asks that its divisor is not 0, and a
divisor made from a whole number is 0 just when the machine's term for that is. -/
theorem nought_right {w a : Nat} {x z : BitVec w} {m : Int} (hx : Right x m a) (hz : z.toInt = 0) :
    ((m : Rat) = 0) ↔ x = z := by
  rw [Rat.intCast_eq_zero_iff, ← hx.1, ← hz]
  exact ⟨BitVec.eq_of_toInt_eq, fun h => h ▸ rfl⟩

/-- Without the sign it is another number. -/
theorem sign_needed : ∃ x : BitVec 68, x.toInt = -1 ∧ (x.toNat : Int) ≠ -1 := ⟨-1, by decide, by decide⟩

/-! ### What a quantifier says -/

/-- `ranged` in Asked.pia: the numbers of the variable's type each have a term,
and a term within the range stands for one of them. `Right` for a bound variable
is what `image` starts from in the quantifier's body. -/
theorem within {w b : Nat} {lo hi : Int} {x y : BitVec w} (hx : x.toInt = lo) (hy : y.toInt = hi)
    (fits : ∀ n, lo ≤ n → n ≤ hi → n.natAbs < 2 ^ b) (z : BitVec w) :
    (x.sle z = true ∧ z.sle y = true) ↔ (lo ≤ z.toInt ∧ z.toInt ≤ hi ∧ Right z z.toInt b) := by
  rw [BitVec.sle_iff_toInt_le, BitVec.sle_iff_toInt_le, hx, hy]
  exact ⟨fun h => ⟨h.1, h.2, rfl, fits _ h.1 h.2⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem has_term {w b : Nat} {n : Int} (h : n.natAbs < 2 ^ b) (hb : b < w) : Right (BitVec.ofInt w n) n b :=
  ⟨by rw [BitVec.toInt_ofInt, kept h hb], h⟩

/-- `quantified` in Asked.pia, of a `forall`. -/
theorem every_right {w b : Nat} {lo hi : Int} {x y : BitVec w} (hx : x.toInt = lo) (hy : y.toInt = hi)
    (fits : ∀ n, lo ≤ n → n ≤ hi → n.natAbs < 2 ^ b) (hb : b < w) {p : BitVec w → Prop} {q : Int → Prop}
    (body : ∀ z n, Right z n b → (p z ↔ q n)) :
    (∀ z, (x.sle z = true ∧ z.sle y = true) → p z) ↔ ∀ n, lo ≤ n → n ≤ hi → q n := by
  constructor
  · intro h n h1 h2
    have r := has_term (w := w) (fits n h1 h2) hb
    refine (body _ _ r).1 (h _ ((within hx hy fits _).2 ?_))
    rw [r.1]
    exact ⟨h1, h2, r⟩
  · intro h z hz
    have r := (within hx hy fits z).1 hz
    exact (body _ _ r.2.2).2 (h _ r.1 r.2.1)

/-- The same of an `exists`. -/
theorem some_right {w b : Nat} {lo hi : Int} {x y : BitVec w} (hx : x.toInt = lo) (hy : y.toInt = hi)
    (fits : ∀ n, lo ≤ n → n ≤ hi → n.natAbs < 2 ^ b) (hb : b < w) {p : BitVec w → Prop} {q : Int → Prop}
    (body : ∀ z n, Right z n b → (p z ↔ q n)) :
    (∃ z, (x.sle z = true ∧ z.sle y = true) ∧ p z) ↔ ∃ n, lo ≤ n ∧ n ≤ hi ∧ q n := by
  constructor
  · intro ⟨z, hz, h⟩
    have r := (within hx hy fits z).1 hz
    exact ⟨_, r.1, r.2.1, (body _ _ r.2.2).1 h⟩
  · intro ⟨n, h1, h2, h⟩
    have r := has_term (w := w) (fits n h1 h2) hb
    refine ⟨_, (within hx hy fits _).2 ?_, (body _ _ r).2 h⟩
    rw [r.1]
    exact ⟨h1, h2, r⟩

/-- `moved_by` in Asked.pia: a variable less something that does not read it goes
over the same numbers as the variable, so a quantifier may have it in the place
of one. -/
theorem every_moved {w : Nat} (c : BitVec w) (p : BitVec w → Prop) : (∀ x, p (x + -c)) ↔ ∀ z, p z :=
  ⟨fun h z => by simpa [BitVec.add_assoc, BitVec.add_right_neg] using h (z + c), fun h x => h (x + -c)⟩

theorem some_moved {w : Nat} (c : BitVec w) (p : BitVec w → Prop) : (∃ x, p (x + -c)) ↔ ∃ z, p z :=
  ⟨fun ⟨x, h⟩ => ⟨x + -c, h⟩, fun ⟨z, h⟩ => ⟨z + c, by simpa [BitVec.add_assoc, BitVec.add_right_neg] using h⟩⟩

/-- What is taken away may not read the variable: `x - x` is one number. -/
theorem moved_needs_another : ∃ p : BitVec 1 → Prop, (∀ x, p (x + -x)) ∧ ¬∀ z, p z :=
  ⟨fun z => z = 0#1, by decide, by decide⟩

/-- The range has to be the type's own: one that leaves a number out says less. -/
theorem range_needed : ∃ q : Int → Prop, (∀ n, 0 ≤ n → n ≤ 1 → q n) ∧ ¬∀ n, 0 ≤ n → n ≤ 2 → q n :=
  ⟨fun n => n ≤ 1, fun _ _ h => h, fun h => by have := h 2 (by decide) (by decide); omega⟩

/-! ### What a loop keeps -/

/-- `keeps` in Asked.pia: `env k` is what the values of the condition's code
are in iteration k. A goal on entry says the invariant with what the loop is
given for its parameters, and one after an iteration with what the body yields,
the variable of a `for` with a step more. Proved, they give it in every
iteration. -/
theorem kept_sound {code : Nat → Step} {param : Nat → Prop} {env : Nat → Nat → Val} (ran : ∀ k, Ran code (env k)) {v : Nat}
    (entry : ∃ actual w r, (∀ p, param p → Term.read r (actual p) = env 0 p) ∧ Says code param actual v w ∧
      w.read r = .truth true)
    (after : ∀ k, env k v = .truth true → ∃ actual w r, (∀ p, param p → Term.read r (actual p) = env (k + 1) p) ∧
      Says code param actual v w ∧ w.read r = .truth true) :
    ∀ k, env k v = .truth true := by
  intro k
  induction k with
  | zero =>
    obtain ⟨_, _, _, args, says, holds⟩ := entry
    rw [← image_sound (ran 0) args says, holds]
  | succ k ih =>
    obtain ⟨_, _, _, args, says, holds⟩ := after k ih
    rw [← image_sound (ran (k + 1)) args says, holds]

/-- `lowers` in Asked.pia: a measure that is never below 0 and less after each
iteration leaves no loop that goes on for ever. -/
theorem lowered_ends {m : Nat → Int} (low : ∀ k, 0 ≤ m k) (less : ∀ k, m (k + 1) < m k) : False := by
  have all : ∀ k : Nat, m k + k ≤ m 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := less k
      omega
  have h := all ((m 0).toNat + 1)
  have := low ((m 0).toNat + 1)
  have := low 0
  omega

/-- `on_leaving` in Asked.pia: `last` is what the values of a `while` loop's
condition are the last time it is worked out. A term that says what the condition
passes on, of terms for what the loop carries then, is what the loop gives. -/
theorem left_sound {code : Nat → Step} {carried : Nat → Prop} {term : Nat → Term} {last : Nat → Val} {r : Nat → Val}
    (ran : Ran code last) (ends : ∀ p, carried p → (term p).read r = last p) {v : Nat} {w : Term}
    (h : Says code carried term v w) : w.read r = last v :=
  image_sound ran ends h

/-- `parting` in Asked.pia: names that are no other value's, each of one value,
can be what the loop carries at its end, and all other names stay what they are. -/
theorem left_names {name : Nat → Nat} (one : ∀ p q, name p = name q → p = q) (last r : Nat → Val) :
    ∃ s : Nat → Val, (∀ p, (Term.const (name p)).read s = last p) ∧ ∀ n, (∀ p, name p ≠ n) → s n = r n := by
  classical
  refine ⟨fun n => if h : ∃ p, name p = n then last h.choose else r n, fun p => ?_, fun n none => ?_⟩
  · have h : ∃ q, name q = name p := ⟨p, rfl⟩
    simp only [Term.read, dif_pos h]
    rw [one _ _ h.choose_spec]
  · have h : ¬∃ p, name p = n := fun ⟨p, hp⟩ => none p hp
    simp only [dif_neg h]

/-- One name for two values would have to be both. -/
theorem left_one_needed : ∃ (name : Nat → Nat) (last : Nat → Val),
    ¬∃ s : Nat → Val, ∀ p, (Term.const (name p)).read s = last p :=
  ⟨fun _ => 0, fun p => .num p, fun ⟨_, h⟩ => by
    have a := h 0
    have b := h 1
    rw [a] at b
    simp at b⟩

/-! ### What a buffer has after a write -/

/-- What the buffers have: `s v i` is element `i` of buffer `v`. -/
abbrev Bufs (V : Type) := Nat → Nat → V

/-- What an `smt.array.store` gives. -/
def putAt {V : Type} (a : Nat → V) (i : Nat) (x : V) : Nat → V := fun j => if j = i then x else a j

/-- `puts` in Written.pia: a `pia.store` to buffer `v` leaves there what was
there with `x` at `i`. -/
theorem put_right {V : Type} {s t : Bufs V} {v i : Nat} {x : V} {w : Nat → V} (had : s v = w)
    (wrote : ∀ j, t v j = if j = i then x else s v j) : t v = putAt w i x := by
  funext j
  rw [wrote j, had]
  rfl

/-- What code may do to the buffers: one operation, two after each other, one of
two branches, or a body any number of times, from none. -/
inductive Does {V : Type} : (Nat → (Bufs V → Bufs V → Prop)) → List Nat → Bufs V → Bufs V → Prop where
  | none (step ops s) : Does step ops s s
  | more (step ops) {s t u} (o : Nat) : o ∈ ops → step o s t → Does step ops t u → Does step ops s u

/-- `there` in Written.pia: a term may choose the value stored only where the
store is reached, as that is where the array is read as what it leaves. It is
`picks` in Values.pia too: a choice may have anything in the place of what an
`abort` gives, as no run goes that way. -/
theorem there_right {T : Type} {reached : Prop} [Decidable reached] {x y : T} (h : reached) : (if reached then x else y) = x := by
  simp [h]

/-- `same_since`: whatever operations of an `if`, a loop or a quantifier run, in
whatever order and however often, a buffer that none has to do with has what it
had before. -/
theorem kept_since {V : Type} {step : Nat → (Bufs V → Bufs V → Prop)} {ops : List Nat} {s t : Bufs V} {v : Nat}
    (leaves : ∀ o ∈ ops, ∀ s t, step o s t → t v = s v) (ran : Does step ops s t) : t v = s v := by
  induction ran with
  | none => rfl
  | more o mem did _ ih => rw [ih, leaves o mem _ _ did]

/-- An operation that writes only some of its operands, `operands`, as a store or
a call does (`unwritten` in Written.pia), leaves a parameter `v` that is none of them, where the other parameters are no part of `v`. -/
theorem apart_right {V : Type} {s t : Bufs V} {v : Nat} {operands : List Nat} (writes : ∀ u, t u ≠ s u → u ∈ operands)
    (apart : ∀ u ∈ operands, u ≠ v) : t v = s v := by
  apply Classical.byContradiction
  intro h
  exact apart v (writes v h) rfl

/-- `flows` in Written.pia: a slice `x` that an operation gives views parts of its
operands, or memory that is new. Where no operand has a part in common with `v`,
neither has `x`, and a write through it leaves `v`. -/
theorem flows_right {M : Type} {part : Nat → M → Prop} {new : M → Prop} {v x : Nat} {operands : List Nat}
    (comes : ∀ m, part x m → new m ∨ ∃ u ∈ operands, part u m) (unseen : ∀ m, new m → ¬ part v m)
    (apart : ∀ u ∈ operands, ∀ m, part u m → ¬ part v m) : ∀ m, part x m → ¬ part v m := by
  intro m hx
  rcases comes m hx with h | ⟨u, hu, h⟩
  · exact unseen m h
  · exact apart u hu m h

/-- `forgets` in Written.pia: an operation that does nothing when the program runs
leaves every buffer, also one that the proof forgets there. -/
theorem forgets_right {V : Type} {s t : Bufs V} {v : Nat} (idle : t = s) : t v = s v := by rw [idle]

/-- `meets` in Written.pia: after an `if`, a buffer has what the branch taken left there. -/
theorem chosen_right {V : Type} {c : Bool} {s t u : Bufs V} {v : Nat} {x y : Nat → V} (one : s v = x) (two : t v = y)
    (after : u = if c then s else t) : u v = if c then x else y := by
  cases c <;> simp_all

/-- `picked` in Written.pia: what an `if` gives is what the branch taken yields, `x`
or `y`, and has what that has where the branch ends, in `s` or `t`. -/
theorem picked_right {V : Type} {c : Bool} {s t u : Bufs V} {v x y : Nat} {a b : Nat → V} (one : s x = a) (two : t y = b)
    (gives : u v = if c then s x else t y) : u v = if c then a else b := by
  rw [gives, one, two]

/-- What the branches yield is needed: what one buffer has there may be something else. -/
theorem picked_needed : ∃ (s : Bufs Nat), s 0 ≠ s 1 :=
  ⟨fun v _ => v, fun h => by simpa using congrFun h 0⟩

/-- `born` in Written.pia: a region is new and all zeros, which
`smt.array.broadcast` gives; and `copied`: a `pia.copy` leaves in one array what
the other has, and what is written to that one later is not seen here. -/
theorem copied_right {V : Type} {s t u : Bufs V} {v x : Nat} {a : Nat → V} (had : s x = a) (copy : t v = s x)
    (later : u v = t v) : u v = a := by
  rw [later, copy, had]

/-- `given_back` in Written.pia: a call whose code returns its parameter gives the
buffer that the operand x is, so its result v holds what x holds after the call,
which is w. -/
theorem back_right {V : Type} {t : Bufs V} {param : Nat → V} {v x : Nat} {w : Nat → V} (operand : param = t x) (gives : t v = param)
    (has : t x = w) : t v = w := by rw [gives, operand, has]

/-- `from_start` in Written.pia: a slice is a view of its buffer's memory, so its
element `i` is the buffer's element `lo + i` in every state, whichever of the two
a write went through. One that starts at 0 has what the buffer has then. -/
theorem front_right {V : Type} {t : Bufs V} {v x lo : Nat} {w : Nat → V} (view : ∀ i, t v i = t x (lo + i)) (start : lo = 0)
    (has : t x = w) : t v = w := by
  funext i
  rw [view, start, Nat.zero_add, has]

/-- A slice that starts later has something else. -/
theorem front_needed : ∃ (t : Bufs Nat), (∀ i, t 0 i = t 1 (1 + i)) ∧ t 0 ≠ t 1 :=
  ⟨fun v i => if v = 0 then 1 + i else i, fun i => by simp, fun h => by simpa using congrFun h 0⟩

/-- What the array copied has after the copy may be something else. -/
theorem copy_before_needed : ∃ (s t u : Bufs Nat), t 0 = s 1 ∧ u 0 = t 0 ∧ u 0 ≠ u 1 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun v _ => v, rfl, rfl, fun h => by simpa using congrFun h 0⟩

/-- `rowed` in Written.pia: a row that the code loads from buffer `x`, whose
elements are arrays, has what `x` had at that index when it was loaded, for as
long as nothing writes the row. The index in the term may have a start of 0
before it. `held` is what the elements of `x` are and `t` what the buffers of
the elements have. -/
theorem row_right {V : Type} {held : Nat → Nat → Nat → V} {t u : Bufs V} {v x i j : Nat} {w : Nat → Nat → V}
    (had : held x = w) (at_place : j = i ∨ j = 0 + i) (load : t v = held x i) (later : u v = t v) : u v = w j := by
  have : j = i := by omega
  rw [later, load, had, this]

/-- What the buffer has at that index later may be another row. -/
theorem row_before_needed : ∃ (held then_ : Nat → Nat → Nat → Nat) (t : Bufs Nat),
    t 0 = held 1 0 ∧ t 0 ≠ then_ 1 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ => 1, fun _ _ => 0, rfl, fun h => by simpa using congrFun h 0⟩

/-- `lodged` in Values.pia and `row_long` in Asked.pia: a slice loaded from buffer `x` is as long as what the
buffer `slots` above `x`, that of the lengths, has at that index. A field of a
buffer of records may have that said by another field `y`, as they are as long. -/
theorem lodged_right {slots x y i j : Nat} {s : Bufs Nat} {len : Nat} {w : Nat → Nat} (had : s (slots + y) = w)
    (alike : s (slots + x) i = s (slots + y) i) (at_place : j = i ∨ j = 0 + i) (load : len = s (slots + x) i) : len = w j := by
  have : j = i := by omega
  rw [load, alike, had, this]

/-- `lies` in Written.pia: what starts at `lo` in a part that starts at `t` in a buffer
has the buffer's elements from `t + lo` on. -/
theorem lies_right {V : Type} {whole inner part : Nat → V} {t lo j : Nat} (outer : ∀ i, inner i = whole (t + i))
    (cut : ∀ i, part i = inner (lo + i)) : part j = whole (t + lo + j) := by
  rw [cut, outer, Nat.add_assoc]

/-- `hits` there: a write at `j` of such a part is one at `t + j` of the buffer. -/
theorem hits_right {V : Type} {whole part : Nat → V} {t i j : Nat} {x : V} (outer : ∀ i, part i = whole (t + i)) :
    (if t + i = t + j then x else whole (t + i)) = if i = j then x else part i := by
  rw [outer]
  by_cases h : i = j
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- `laid` in Written.pia: a buffer of slices has one, `u`, stored at `i`, and keeps it
there until `v` is read at `i`. So `v` is `u`, and has in any memory what `u` has. -/
theorem laid_right {R V : Type} {before after later : Nat → R} {has : R → Nat → V} {u v : R} {i : Nat}
    (store : ∀ j, after j = if j = i then u else before j) (kept : later i = after i) (load : v = later i) : has v = has u := by
  rw [load, kept, store, if_pos rfl]

/-- `drawn` in Promises.pia: the contract reads at `i` what the buffer has when the
function returns, which is what the slice `u` has that was stored there last. -/
theorem drawn_right {R V : Type} {before after last : Nat → R} {has : R → Nat → V} {u : R} {i : Nat}
    (store : ∀ j, after j = if j = i then u else before j) (kept : last i = after i) : has (last i) = has u :=
  laid_right store kept rfl

/-- Where something else was stored there since, it is not. -/
theorem drawn_needed : ∃ (before after last : Nat → Nat) (has : Nat → Nat → Nat),
    (∀ j, after j = if j = 0 then 1 else before j) ∧ has (last 0) ≠ has 1 :=
  ⟨fun _ => 0, fun j => if j = 0 then 1 else 0, fun _ => 0, fun r _ => r, fun _ => rfl, fun h => by simpa using congrFun h 0⟩

/-- `forked` in Given.pia: each arm of an `if` leaves `w` there, so the `if` does. -/
theorem forked_right {V : Type} {c : Prop} [Decidable c] {s t w : Nat → V} (h : s = w) (h' : t = w) : (if c then s else t) = w := by
  rw [h, h', ite_self]

/-- One arm is not enough. -/
theorem forked_needed : ∃ (c : Bool) (s t w : Nat → Nat), s = w ∧ (if c then s else t) ≠ w :=
  ⟨false, fun _ => 0, fun _ => 1, fun _ => 0, rfl, fun h => by simpa using congrFun h 0⟩

/-- `bare` in Written.pia: a slice without elements has in every memory what it had
in another, whatever was written. -/
theorem bare_right {V : Type} {has has' : Nat → V} {n : Nat} (none : n = 0) : ∀ j, j < n → has' j = has j :=
  fun j h => absurd h (by omega)

/-- `outlasts` in Written.pia: what a buffer of rows has at `i` is what the row `v`
there has. What leaves the buffer what it has leaves the row what it has. -/
theorem outlasts_right {V : Type} {t u : Bufs V} {has has' : Nat → Nat → V} {v i : Nat}
    (row : t v = has i) (row' : u v = has' i) (kept : has' = has) : u v = t v := by
  rw [row', kept, row]

/-- Where the buffer has another row at `i` after, `v` is no longer what it has there. -/
theorem outlasts_needed : ∃ (t u : Bufs Nat) (has has' : Nat → Nat → Nat), t 0 = has 0 ∧ has' = has ∧ u 0 ≠ t 0 :=
  ⟨fun _ _ => 0, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, rfl, rfl, fun h => by simpa using congrFun h 0⟩

/-- `restores` in Written.pia: a store at `i` of the row that was loaded from there
leaves every row what it had, if the buffer has kept what it had since. -/
theorem restores_right {R V : Type} {loaded before after : Nat → R} {has : R → Nat → V} {x : R} {i : Nat}
    (load : x = loaded i) (kept : before = loaded) (store : ∀ j, after j = if j = i then x else before j) (j : Nat) :
    has (after j) = has (before j) := by
  rw [store]
  by_cases h : j = i
  · rw [if_pos h, load, kept, h]
  · rw [if_neg h]

/-- A row that was loaded from another place is something else there. -/
theorem restores_needed : ∃ (before after : Nat → Nat) (x : Nat),
    x = before 1 ∧ (∀ j, after j = if j = 0 then x else before j) ∧ after 0 ≠ before 0 :=
  ⟨fun j => j, fun j => if j = 0 then 1 else j, 1, rfl, fun _ => rfl, by decide⟩

/-- The array that constant data's term is, or that of an array that a definition
works out: the values listed, each put at its place in turn, over `b`. -/
def listed {V : Type} (b : V) (xs : List V) : Nat → Nat → V
  | 0 => fun _ => b
  | k + 1 => fun j => if j = k then xs.getD k b else listed b xs k j

/-- `lists` in Listed.pia and `built` in Built.pia: after as many as there are,
each place has the value that the list has there. -/
theorem listed_right {V : Type} (b : V) (xs : List V) {j : Nat} (h : j < xs.length) : listed b xs xs.length j = xs.getD j b := by
  have : ∀ k, j < k → listed b xs k j = xs.getD j b := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      by_cases e : j = k
      · simp [listed, e]
      · simp only [listed, ite_eq_right e]; exact ih (by omega)
  exact this _ h

/-- `based` in Listed.pia: where `b` is a value of the elements' type, 0 or the
first of them, each place has one, past the last too. A fact that puts every element
of a buffer in its type's range does not ask whether the index is below its length. -/
theorem based_right {V : Type} {good : V → Prop} {b : V} {xs : List V} (first : good b) (all : ∀ x ∈ xs, good x) (k j : Nat) :
    good (listed b xs k j) := by
  induction k with
  | zero => exact first
  | succ k ih =>
    by_cases e : j = k
    · simp only [listed, ite_eq_left e]
      by_cases h : k < xs.length
      · rw [List.getD, List.getElem?_eq_getElem h]; exact all _ (List.getElem_mem h)
      · rw [List.getD, List.getElem?_eq_none (by omega)]; exact first
    · simp only [listed, ite_eq_right e]; exact ih

/-- #2477: over 0, one of a type that has no 0 breaks that fact. -/
theorem based_needed : ∃ (xs : List Int) (j : Nat), (∀ x ∈ xs, 1 ≤ x) ∧ ¬1 ≤ listed 0 xs xs.length j :=
  ⟨[1, 2], 2, by decide, by decide⟩

/-- `fetched` in Values.pia, of constant data: a load of it, whose term may count the index from a
start of 0 (`at_place`), gives the number that the list has there. -/
theorem filed_right (b : Int) (xs : List Int) {i j : Nat} (h : j < xs.length) (at_place : i = j ∨ i = 0 + j) :
    listed b xs xs.length i = xs.getD j b := by
  have e : i = j := by omega
  rw [e, listed_right b xs h]

/-- A slice that starts further on has other numbers at the same places. -/
theorem from_first_needed : ∃ (xs : List Int) (lo j : Nat), lo + j < xs.length ∧ xs.getD (lo + j) 0 ≠ listed 0 xs xs.length j :=
  ⟨[1, 2], 1, 0, by decide, by decide⟩

/-- `has_later` in Given.pia: what a buffer has later is what it had before
operations that all leave it. -/
theorem kept_until {V : Type} {step : Nat → (Bufs V → Bufs V → Prop)} {ops : List Nat} {s t : Bufs V} {v : Nat} {x : Nat → V}
    (leaves : ∀ o ∈ ops, ∀ s t, step o s t → t v = s v) (ran : Does step ops s t) (later : t v = x) : s v = x :=
  (kept_since leaves ran).symm.trans later

/-- What a store of `x` into place `i` of buffer `v` does, where what the elements
of a buffer have beside their contents is what the buffer `slots` above it has:
`left` is what the store leaves of its element there, or nothing for a part of one
that stays in its slot. -/
def storeAt {V : Type} (slots : Nat) (s : Bufs V) (v i : Nat) (x : V) (left : Option V) : Bufs V := fun u =>
  if u = v then putAt (s v) i x else if u = slots + v then (match left with | some y => putAt (s u) i y | none => s u) else s u

/-- `fills` in Written.pia: what the elements have beside their contents changes
at that place alone, to what the store leaves there. `told` keeps the two arrays of
a buffer apart, as a buffer is below `slots`. -/
theorem fills_right {V : Type} {slots v i : Nat} {s : Bufs V} {x y : V} {w : Nat → V} (low : v < slots)
    (had : s (slots + v) = w) : storeAt slots s v i x (some y) (slots + v) = putAt w i y := by
  have : slots ≠ 0 := by omega
  simp [storeAt, this, had]

/-- `element_kept`: a store of a part of an element leaves them all. -/
theorem element_kept {V : Type} {slots v i : Nat} {s : Bufs V} {x : V} (low : v < slots) :
    storeAt slots s v i x none (slots + v) = s (slots + v) := by
  have : slots ≠ 0 := by omega
  simp [storeAt, this]

/-- A store that moves an element out, or fills its slot, does not. -/
theorem mark_needed : ∃ s : Bufs Nat, storeAt 1 s 0 0 5 (some 0) (1 + 0) ≠ s (1 + 0) :=
  ⟨fun _ _ => 1, fun h => by have := congrFun h 0; simp [storeAt, putAt] at this⟩

/-- `vacant` and `slotted` in Asked.pia: a buffer's elements have `marks` beside
them, 0 for one that was moved out, and the array has the right term for each. So
the term that asks whether its element at the place is 0 says whether the slot at
that index is empty, and its negation that it is full. `lent` there reads the
length of a slice from such an array, by the same step for the element. -/
theorem vacant_right {w b e : Nat} {a : BitVec w → BitVec w} {marks : Int → Int} {i z : BitVec w} {n : Int}
    (ha : ∀ (j : BitVec w) (m : Int) (c : Nat), Right j m c → Right (a j) (marks m) b) (hi : Right i n e)
    (hz : z.toInt = 0) : (a i = z ↔ marks n = 0) := by
  have h := ha i n e hi
  constructor
  · intro h1; rw [← h.1, h1, hz]
  · intro h1; exact BitVec.eq_of_toInt_eq (by rw [h.1, h1, hz])

/-- The array of the contents does not say so: an element may be 0. -/
theorem beside_needed : ∃ (s : Bufs Nat), s 0 0 = 0 ∧ s 1 0 ≠ 0 :=
  ⟨fun v _ => v, rfl, by decide⟩

/-- An operation that has the buffer may change it. -/
theorem apart_needed : ∃ (s t : Bufs Nat) (v : Nat), (∀ u, t u ≠ s u → u ∈ [v]) ∧ t v ≠ s v :=
  ⟨fun _ _ => 0, fun u _ => if u = 0 then 1 else 0, 0,
    fun u h => by
      by_cases hu : u = 0
      · simp [hu]
      · exact absurd (by funext i; simp [hu]) h,
    fun h => by have := congrFun h 0; simp at this⟩

/-- `freed` in Asked.pia: a quantifier may say first that what it reads are
numbers of their types. That is so of every element where the array has only
such, so the quantifier says no less without it. -/
theorem freed_right {D : Type} {ok body : D → Prop} (sure : ∀ d, ok d) : (∀ d, ok d → body d) ↔ ∀ d, body d :=
  ⟨fun h d => h d (sure d), fun h d _ => h d⟩

/-- Another condition may leave out what the code says. -/
theorem freed_needed : ∃ (ok body : Nat → Prop), (∀ d, ok d → body d) ∧ ¬∀ d, body d :=
  ⟨fun _ => False, fun _ => False, fun _ h => h, fun h => h 0⟩

/-- `guards` in Asked.pia: what a quantifier says first may have more in it than
that its variable is in its type's range, `inside`. Where the facts `known`, which
the goal has, make the rest true of every value that is inside, as the second
part of an `and` may take the first as given (`whole` in Always.pia, by
`built_sound` in CallFacts.lean), the quantifier says neither less nor more
without it, so a goal may have it on either side of an `implies`. Of a
stand-in, and of an `int` whose sort is that of the integers, which have all the
values of their sort, `inside` is true. -/
theorem guard_right {D : Type} {known : Prop} {inside always body : D → Prop}
    (sure : known → ∀ d, inside d → always d) (h : known) :
    ((∀ d, inside d ∧ always d → body d) ↔ ∀ d, inside d → body d) ∧
    ((∃ d, (inside d ∧ always d) ∧ body d) ↔ ∃ d, inside d ∧ body d) :=
  ⟨⟨fun k d i => k d ⟨i, sure h d i⟩, fun k d i => k d i.1⟩,
   ⟨fun ⟨d, i, b⟩ => ⟨d, i.1, b⟩, fun ⟨d, i, b⟩ => ⟨d, ⟨i, sure h d i⟩, b⟩⟩⟩

/-- The same of a claim with no quantifier (`bared` in Asked.pia). -/
theorem first_right {known always claim : Prop} (sure : known → always) (h : known) : (always → claim) ↔ claim :=
  ⟨fun k => k (sure h), fun k _ => k⟩

/-- A `forall` may not leave out its variable's range, though it then says more:
what assumes it says less. So only a stand-in's and an `int`'s have none
(`stand_in`, `any_int`). -/
theorem stand_needed : ∃ (inside body : Nat → Prop) (claim : Prop),
    ((∀ d, body d) → claim) ∧ ¬((∀ d, inside d → body d) → claim) :=
  ⟨fun d => d < 1, fun d => d < 1, False, fun h => absurd (h 1) (by decide), fun h => h fun _ i => i⟩

/-! ### What matters only under a condition -/

/-- What a specification is made of: `and`, `or` and `implies` work both of
their sides out, a `leaf` is a part that no condition is on, and an operation
whose goal is `g` gives `v` where `g` holds and may give anything where not. -/
inductive Part where
  | leaf : Prop → Part
  | goal : (g v : Prop) → Part
  | not : Part → Part
  | and : Part → Part → Part
  | or : Part → Part → Part
  | implies : Part → Part → Part

/-- What it says, `junk` being what operations give whose goals do not hold. -/
def Part.says (junk : Prop → Prop) : Part → Prop
  | .leaf p => p
  | .goal g v => (g ∧ v) ∨ (¬g ∧ junk v)
  | .not a => ¬a.says junk
  | .and a b => a.says junk ∧ b.says junk
  | .or a b => a.says junk ∨ b.says junk
  | .implies a b => a.says junk → b.says junk

/-- The goals of its operations, each where the left sides before it leave the
answer open: what `needed` in Needed.pia lets them assume. -/
def Part.asks (junk : Prop → Prop) : Part → Prop
  | .leaf _ => True
  | .goal g _ => g
  | .not a => a.asks junk
  | .and a b => a.asks junk ∧ (a.says junk → b.asks junk)
  | .or a b => a.asks junk ∧ (¬a.says junk → b.asks junk)
  | .implies a b => a.asks junk ∧ (a.says junk → b.asks junk)

/-- When those goals hold, what it says does not hang on what an operation gives
where its goal does not hold. -/
theorem needed_sound {j k : Prop → Prop} : ∀ p : Part, p.asks j → (p.says j ↔ p.says k)
  | .leaf _, _ => Iff.rfl
  | .goal g v, h => by
    have hg : g := h
    simp [Part.says, hg]
  | .not a, h => not_congr (needed_sound a h)
  | .and a b, h => by
    have ha := needed_sound (k := k) a h.1
    constructor
    · intro s; exact ⟨ha.1 s.1, (needed_sound b (h.2 s.1)).1 s.2⟩
    · intro s; exact ⟨ha.2 s.1, (needed_sound b (h.2 (ha.2 s.1))).2 s.2⟩
  | .or a b, h => by
    have ha := needed_sound (k := k) a h.1
    by_cases l : a.says j
    · exact ⟨fun _ => .inl (ha.1 l), fun _ => .inl l⟩
    · have hb := needed_sound (k := k) b (h.2 l)
      exact or_congr ha hb
  | .implies a b, h => by
    have ha := needed_sound (k := k) a h.1
    constructor
    · intro s l; exact (needed_sound b (h.2 (ha.2 l))).1 (s (ha.2 l))
    · intro s l; exact (needed_sound b (h.2 l)).2 (s (ha.1 l))

/-- The left side has no such condition: its goal has to hold even where the
right one settles nothing, as here, or what it says hangs on `junk`. -/
theorem left_side_needed : ∃ (g v : Prop) (j k : Prop → Prop),
    ¬((Part.or (.goal g v) (.leaf False)).says j ↔ (Part.or (.goal g v) (.leaf False)).says k) :=
  ⟨False, True, fun _ => True, fun _ => False, by simp [Part.says]⟩

/-! ### What a contract says of its types -/

/-- `between` in Typed.pia: two literals that are the bounds of a value's type,
in a sort with room for both, are around its term. The value of a type is one
that its bounds are around, so the row says nothing that the type does not. -/
theorem between_right {w b : Nat} {lo hi n : Int} {x y z : BitVec w} (hx : x.toInt = lo) (hy : y.toInt = hi)
    (hz : Right z n b) : (x.sle z = true ∧ z.sle y = true) ↔ (lo ≤ n ∧ n ≤ hi) := by
  rw [BitVec.sle_iff_toInt_le, BitVec.sle_iff_toInt_le, hx, hy, hz.1]

/-- `target_row` in Targets.pia: what is proved of any value that a constant of the
target's theory may have there, where it is said to be what one function gives, is so
of what that function gives, which is what the constant is. -/
theorem target_right {α : Type} {P : α → Prop} {gives : α} (proof : ∀ constant, constant = gives → P constant) :
    P gives := proof gives rfl

/-- The same of each element of a buffer, whose array has its term at each place,
and of the length of each slice that a buffer holds (`of_lengths` in Typed.pia),
whose bounds are those of an index. `bounds_in` in Asked.pia is each half of it,
for a buffer that an operation in a quantifier is given.
For `held_row` in Contents.pia the array is one that the goals name, read as what
the buffer has in the state that the name is for. -/
theorem elements_right {w b : Nat} {lo hi : Int} {x y : BitVec w} (hx : x.toInt = lo) (hy : y.toInt = hi)
    {a : Int → BitVec w} {xs : Int → Int} (ha : ∀ j, Right (a j) (xs j) b) (typed : ∀ j, lo ≤ xs j ∧ xs j ≤ hi) :
    ∀ j, x.sle (a j) = true ∧ (a j).sle y = true :=
  fun j => (between_right hx hy (ha j)).2 (typed j)

/-- Without room for a bound, its literal is another number: a row of 8 bits that
says at most 255 says at most -1, which a `u8` is not. -/
theorem type_room_needed : ∃ z : BitVec 8, Right z 1 1 ∧ (1 : Int) ≤ 255 ∧ z.sle (BitVec.ofInt 8 255) = false :=
  ⟨1, ⟨by decide, by decide⟩, by decide, by decide⟩

/-! ### What a function gives -/

/-- `given_back` in Returns.pia: the contract has the constant m for what the
function returns, value v of its code, and says that m is the term w, made of the
constants it has for the parameters. That holds for any arguments. -/
theorem given_back {code : Nat → Step} {param : Nat → Prop} {actual : Nat → Term} {env : Nat → Val} {r : Nat → Val}
    (ran : Ran code env) (args : ∀ p, param p → (actual p).read r = env p) {v m : Nat} {w : Term}
    (gives : r m = env v) (h : Says code param actual v w) : (Term.const m).read r = w.read r := by
  rw [Term.read, gives, image_sound ran args h]

/-- `restated` in Restated.pia: a row w of a contract says value v of the function's
code, the operand of an `ensures`, with what the contract has for the parameters
and for what the function returns. A goal of that `ensures` shows that v is true
each time, so the row is. Nothing here is of how many bits a term has: `Right` asks
only that there is room for the number. -/
theorem restated_sound {code : Nat → Step} {there : Nat → Prop} {actual : Nat → Term} {env : Nat → Val} {r : Nat → Val}
    (ran : Ran code env) (args : ∀ p, there p → (actual p).read r = env p) {v : Nat} {w : Term}
    (claimed : env v = .truth true) (h : Says code there actual v w) : w.read r = .truth true :=
  (image_sound ran args h).trans claimed

/-- `sworn` in Restated.pia: a row w of a contract, which each call proves, says
value v of the function's code, the operand of a `requires`. So v is true each time
that the function runs, and what another function proved of the same code from its
own `requires` holds of this one. -/
theorem sworn_sound {code : Nat → Step} {there : Nat → Prop} {actual : Nat → Term} {env : Nat → Val} {r : Nat → Val}
    (ran : Ran code env) (args : ∀ p, there p → (actual p).read r = env p) {v : Nat} {w : Term}
    (asked : w.read r = .truth true) (h : Says code there actual v w) : env v = .truth true :=
  (image_sound ran args h).symm.trans asked

/-- `claimed` in Raised.pia: and a fact x of the function's goals that says v too, with
the goals' own terms for its parameters, is so. -/
theorem claimed_sound {code : Nat → Step} {there there' : Nat → Prop} {actual actual' : Nat → Term} {env : Nat → Val}
    {r r' : Nat → Val} (ran : Ran code env) (args : ∀ p, there p → (actual p).read r = env p)
    (args' : ∀ p, there' p → (actual' p).read r' = env p) {v : Nat} {w x : Term}
    (asked : w.read r = .truth true) (h : Says code there actual v w) (h' : Says code there' actual' v x) :
    x.read r' = .truth true :=
  (image_sound ran args' h').trans (sworn_sound ran args asked h)

/-- `sworn`: a contract that asks for less. A call meets it, and what the function
needs is not so. -/
theorem sworn_needed : ∃ (need ask : Nat → Prop) (says : Nat → Prop), (∀ x, need x → ask x) ∧
    (∀ x, need x → says x) ∧ ∃ x, ask x ∧ ¬ says x :=
  ⟨fun x => x ≤ 1, fun _ => True, fun x => x ≤ 1, fun _ _ => trivial, fun _ h => h, 2, trivial, by omega⟩

/-- `only` in Restated.pia: the contract has one constant for two values, which `args`
rules out where the values differ. -/
theorem only_one_needed : ∃ (env r : Nat → Val) (actual : Nat → Term),
    actual 0 = .const 0 ∧ actual 1 = .const 0 ∧ (actual 0).read r = env 0 ∧ (actual 1).read r ≠ env 1 :=
  ⟨fun v => .num v, fun _ => .num 0, fun _ => .const 0, rfl, rfl, by simp [Term.read], by simp [Term.read]⟩

/-- `named_back` in Returns.pia: where equal arguments give equal results there is
one function F that every call's result is of its arguments, and that is what the
function's name stands for. A row that says so says nothing more. Of a function
that counts its calls there is no such F, so `repeats` asks for one whose
operations each do the same every time (`same_run`) and that calls only such
functions. -/
theorem named_back {Run : Type} (args : Run → List Val) (gives : Run → Val)
    (pure : ∀ a b, args a = args b → gives a = gives b) : ∃ F : List Val → Val, ∀ a, gives a = F (args a) := by
  classical
  refine ⟨fun l => if h : ∃ a, args a = l then gives h.choose else .num 0, fun a => ?_⟩
  have h : ∃ b, args b = args a := ⟨a, rfl⟩
  simp only [h, dite_eq_left]
  exact pure _ _ h.choose_spec.symm

/-- `defined` in Specified.pia: what goals take a function of a specification to mean.
Its row says, of arguments that it may be called with, that its name gives what its
code gives, where the code may call the function again for others that it may be
called with, and of any arguments that the name gives a value of the result's type.
There is a function that does both, and it gives what the function gives. -/
theorem defined_right {Args : Type} {may : Args → Prop} {good : Val → Prop} (some : ∃ v, good v)
    (gives : Args → Val) (typed : ∀ a, may a → good (gives a)) (body : (Args → Val) → Args → Val)
    (code : ∀ G : Args → Val, (∀ a, may a → G a = gives a) → ∀ a, may a → body G a = gives a) :
    ∃ F : Args → Val, (∀ a, may a → F a = body F a) ∧ (∀ a, good (F a)) ∧ ∀ a, may a → F a = gives a := by
  classical
  have same : ∀ a, may a → (if may a then gives a else some.choose) = gives a := fun a h => by simp [h]
  refine ⟨fun a => if may a then gives a else some.choose, fun a h => ?_, fun a => ?_, same⟩
  · exact (same a h).trans (code _ same a h).symm
  · by_cases h : may a
    · simpa [h] using typed a h
    · simpa [h] using some.choose_spec

/-- `asks_all` in Specified.pia: the row has to ask for arguments that the function
may be called with. This one counts down to 0, and gives nothing below 0. -/
theorem asked_needed : ¬∃ F : Int → Int, (∀ n, F n = if n = 0 then 0 else F (n - 1) + 1) ∧ ∀ n, 0 ≤ F n := by
  rintro ⟨F, step, low⟩
  have down : ∀ k : Nat, F (-1) = F (-1 - k) + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (-1 - k)
      rw [ite_eq_right (by omega)] at h
      have e : (-1 - (k : Int) - 1) = -1 - ((k + 1 : Nat) : Int) := by omega
      rw [e] at h
      omega
  have h := down (F (-1)).toNat.succ
  have l := low (-1 - ((F (-1)).toNat.succ : Nat))
  have p := low (-1)
  omega

open Classical in
/-- What each function gives, where the terms of the loose ones are read through n
calls. -/
noncomputable def upto {Fn Args : Type} (may : Fn → Args → Prop) (loose : Fn → Prop) (gives other : Fn → Args → Val)
    (body : Fn → (Fn → Args → Val) → Args → Val) : Nat → Fn → Args → Val
  | 0 => fun i a => if may i a then gives i a else other i a
  | n + 1 => fun i a => if may i a then gives i a else if loose i then body i (upto may loose gives other body n) a else other i a

/-- `upheld` in Restated.pia: what a function in a specification promises. Each call
keeps P of its arguments and its result, which its goals say, and F is what its name
stands for (`named_back`), so P holds of F's value for the arguments of any call. A
row asks for all that a call needs, so its arguments are those of one. -/
theorem vowed_right {Run : Type} (args : Run → List Val) (gives : Run → Val) (F : List Val → Val)
    (named : ∀ a, gives a = F (args a)) (P : List Val → Val → Prop) (kept : ∀ a, P (args a) (gives a))
    (asked : List Val → Prop) (may : ∀ l, asked l → ∃ a, args a = l) : ∀ l, asked l → P l (F l) := by
  intro l h
  obtain ⟨a, rfl⟩ := may l h
  exact named a ▸ kept a

/-- Of arguments that no call has, the promise may be false. -/
theorem vowed_needed : ∃ (args : Unit → List Val) (gives : Unit → Val) (F : List Val → Val) (P : List Val → Val → Prop),
    (∀ a, gives a = F (args a)) ∧ (∀ a, P (args a) (gives a)) ∧ ¬ ∀ l, P l (F l) :=
  ⟨fun _ => [], fun _ => .num 0, fun _ => .num 0, fun l _ => l = [], fun _ => rfl, fun _ => rfl,
    fun h => by simpa using h [.num 0]⟩

/-- `loose` in Specified.pia: a definition that cannot reach itself through its calls
holds of any arguments. Function i has the height `high i`, no call goes up from it,
and of a loose one each goes down. What each gives where it may be called is `gives`,
and `body` is its term, which reads only what it calls. One family F of functions is
all of them at once: it gives what they give, meets the term of each where that may
be called, and of a loose one everywhere. -/
theorem loose_right {Fn Args : Type} (high : Fn → Nat) (loose : Fn → Prop) (calls : Fn → Fn → Prop)
    (down : ∀ i, loose i → ∀ j, calls i j → high j < high i)
    {may : Fn → Args → Prop} {good : Fn → Val → Prop} (some : ∀ i, ∃ v, good i v)
    (gives : Fn → Args → Val) (typed : ∀ i a, may i a → good i (gives i a))
    (body : Fn → (Fn → Args → Val) → Args → Val)
    (reads : ∀ i G H, (∀ j, calls i j → G j = H j) → body i G = body i H)
    (fits : ∀ i, loose i → ∀ G a, good i (body i G a))
    (code : ∀ G : Fn → Args → Val, (∀ i a, may i a → G i a = gives i a) → ∀ i a, may i a → body i G a = gives i a) :
    ∃ F : Fn → Args → Val, (∀ i a, may i a → F i a = gives i a) ∧ (∀ i a, may i a → F i a = body i F a) ∧
      (∀ i, loose i → ∀ a, F i a = body i F a) ∧ ∀ i a, good i (F i a) := by
  classical
  let U := upto may loose gives (fun i _ => (some i).choose) body
  have same : ∀ n i a, may i a → U n i a = gives i a := by
    intro n i a h
    cases n <;> simp [U, upto, h]
  have still : ∀ n i, high i < n → U (n + 1) i = U n i := by
    intro n
    induction n with
    | zero => intro i h; omega
    | succ n ih =>
      intro i h
      funext a
      by_cases m : may i a
      · exact (same _ i a m).trans (same _ i a m).symm
      by_cases l : loose i
      · have e : body i (U (n + 1)) = body i (U n) :=
          reads i _ _ fun j c => ih j (by have := down i l j c; omega)
        simpa [U, upto, m, l] using congrFun e a
      · simp [U, upto, m, l]
  have later : ∀ k n i, high i < n → U (n + k) i = U n i := by
    intro k
    induction k with
    | zero => intro n i _; rfl
    | succ k ih => intro n i h; exact (still (n + k) i (by omega)).trans (ih n i h)
  let F : Fn → Args → Val := fun i => U (high i + 1) i
  have right : ∀ i a, may i a → F i a = gives i a := fun i a h => same _ i a h
  have wide : ∀ i, loose i → ∀ a, F i a = body i F a := by
    intro i l a
    by_cases m : may i a
    · exact (right i a m).trans (code F right i a m).symm
    have e : body i (U (high i)) = body i F := reads i _ _ fun j c => by
      have h := down i l j c
      have g := later (high i - (high j + 1)) (high j + 1) j (by omega)
      rw [show high j + 1 + (high i - (high j + 1)) = high i by omega] at g
      exact g
    rw [← e]
    simp [F, U, upto, m, l]
  refine ⟨F, right, fun i a h => (right i a h).trans (code F right i a h).symm, wide, fun i a => ?_⟩
  by_cases m : may i a
  · rw [right i a m]; exact typed i a m
  by_cases l : loose i
  · rw [wide i l a]; exact fits i l _ a
  · simpa [F, U, upto, m, l] using (some i).choose_spec

/-- The calls of a loose function have to go down: no two are each what the other is
not and what it is. -/
theorem down_needed : ¬∃ p q : Bool, p = !q ∧ q = p := by decide

/-- `founded` in Specified.pia: a quantifier in a definition may have, before its
body, what is so of the functions called in it. The definition of g is what its
code gives when that is so, and it counts when each such thing is about a function
lower than g. Then all definitions are what the code gives, as the lowest leans on
none. -/
theorem founded_right {Fn : Type} (high : Fn → Nat) (right : Fn → Prop)
    (row : ∀ g, (∀ f, high f < high g → right f) → right g) : ∀ g, right g := by
  intro g
  induction h : high g using Nat.strongRecOn generalizing g with
  | _ n ih => exact row g fun f lt => ih (high f) (h ▸ lt) f rfl

/-- With a function as high as g, which may be g, nothing need be right. -/
theorem lower_needed : ∃ (high : Unit → Nat) (right : Unit → Prop),
    (∀ g, (∀ f, high f ≤ high g → right f) → right g) ∧ ¬ ∀ g, right g :=
  ⟨fun _ => 0, fun _ => False, fun _ h => h () (Nat.le_refl 0), fun h => h ()⟩

/-- `all_tied` in Returns.pia: a row's constant for what a buffer holds has to be the
one that it has for that parameter. Another is no parameter's, and may be anything. -/
theorem tied_needed : ∃ (env r : Nat → Val) (actual : Nat → Term),
    (actual 0).read r = env 0 ∧ (Term.const 1).read r ≠ env 0 :=
  ⟨fun _ => .num 0, fun v => .num v, fun _ => .const 0, by simp [Term.read], by simp [Term.read]⟩

/-- `met_same` in Returns.pia: what a generic's proof shows with a requirement of a
concept as any function of its arguments holds where a function that gives the same
for the same arguments meets it. Of one that does not, such as one that counts its
calls, it need not hold (`met_needed`), so an instance that calls one is not
settled by that proof. -/
theorem met_same {Run : Type} (args : Run → List Val) (P : (Run → Val) → Prop)
    (proof : ∀ F : List Val → Val, P fun a => F (args a)) (gives : Run → Val)
    (pure : ∀ a b, args a = args b → gives a = gives b) : P gives := by
  obtain ⟨F, h⟩ := named_back args gives pure
  have same : gives = fun a => F (args a) := funext h
  rw [same]
  exact proof F

theorem met_needed : ∃ (P : (Bool → Val) → Prop) (gives : Bool → Val),
    (∀ F : List Val → Val, P fun _ => F []) ∧ ¬ P gives :=
  ⟨fun g => g true = g false, fun b => .num (if b then 1 else 0), fun _ => rfl, by simp⟩

/-- What a function's code is made of: an operation, one part after another, an
`if` and a loop. An operation has the values and buffers there are, its own arrays
too, and the rest of the world, which a clock reads. -/
inductive Code (S W : Type) where
  | step (f : S → W → S)
  | seq (a b : Code S W)
  | cond (c : S → Bool) (a b : Code S W)
  | loop (c : S → Bool) (a : Code S W)

/-- What it leaves of them, `w` being that world. -/
inductive Code.Runs {S W : Type} (w : W) : Code S W → S → S → Prop where
  | step {f s} : Runs w (.step f) s (f s w)
  | seq {a b s t u} : Runs w a s t → Runs w b t u → Runs w (.seq a b) s u
  | yes {c a b s t} : c s = true → Runs w a s t → Runs w (.cond c a b) s t
  | no {c a b s t} : c s = false → Runs w b s t → Runs w (.cond c a b) s t
  | last {c a s} : c s = false → Runs w (.loop c a) s s
  | next {c a s t u} : c s = true → Runs w a s t → Runs w (.loop c a) t u → Runs w (.loop c a) s u

/-- `constant_so` in Returns.pia: no operation reads that world. -/
def Code.Steady {S W : Type} : Code S W → Prop
  | .step f => ∀ s w w', f s w = f s w'
  | .seq a b | .cond _ a b => a.Steady ∧ b.Steady
  | .loop _ a => a.Steady

/-- `repeats` in Returns.pia: such code leaves the same each time, whatever it
writes, so it gives the same for the same arguments. -/
theorem same_run {S W : Type} {w w' : W} {p : Code S W} {s t u : S} (steady : p.Steady) (one : p.Runs w s t)
    (two : p.Runs w' s u) : t = u := by
  induction one generalizing u with
  | step => cases two; exact steady _ _ _
  | seq _ _ ha hb =>
    cases two with
    | seq a b => cases ha steady.1 a; exact hb steady.2 b
  | yes h _ ha =>
    cases two with
    | yes _ a => exact ha steady.1 a
    | no h' _ => simp [h] at h'
  | no h _ hb =>
    cases two with
    | yes h' _ => simp [h] at h'
    | no _ b => exact hb steady.2 b
  | last h =>
    cases two with
    | last _ => rfl
    | next h' _ _ => simp [h] at h'
  | next h _ _ ha hl =>
    cases two with
    | last h' => simp [h] at h'
    | next _ a b => cases ha steady a; exact hl steady b

/-- One that reads a clock does not. -/
theorem steady_needed : ∃ (p : Code Nat Nat) (t u : Nat), p.Runs 0 0 t ∧ p.Runs 1 0 u ∧ t ≠ u :=
  ⟨.step fun _ w => w, 0, 1, .step, .step, by decide⟩

/-- Every parameter has to be there: no F gives the second of two numbers from
the first alone. -/
theorem parameters_needed : ¬∃ F : List Val → Val, ∀ a : Int × Int, Val.num a.2 = F [.num a.1] := by
  rintro ⟨F, h⟩
  have := (h (0, 0)).trans (h (0, 1)).symm
  simp at this

/-- So has a name of its own: two functions that share one would give the same. -/
theorem own_name_needed : ¬∃ F : List Val → Val, (∀ a : Int, Val.num a = F [.num a]) ∧ ∀ a : Int, Val.num (a + 1) = F [.num a] := by
  rintro ⟨F, h, g⟩
  have := (h 0).trans (g 0).symm
  simp at this

/-- `puts` in Inlined.pia: term w is term x with other terms in the place of its
constants, `passed c t` when t is there for c. A constant with no such term has
none in w. -/
inductive Puts (passed : Nat → Term → Prop) : Term → Term → Prop where
  | arg {c : Nat} {t : Term} : passed c t → Puts passed (.const c) t
  | over {f : List Val → Val} {xs ws : List Term} : (len : ws.length = xs.length) →
      (∀ i (h : i < xs.length), Puts passed xs[i] (ws[i]'(len ▸ h))) → Puts passed (.over f xs) (.over f ws)
  | ite {c x y c' x' y' : Term} : Puts passed c c' → Puts passed x x' → Puts passed y y' →
      Puts passed (.ite c x y) (.ite c' x' y')

/-- Such a term is what x is when each constant is read as what is there for it. -/
theorem put_sound {passed : Nat → Term → Prop} {r s : Nat → Val} (same : ∀ c t, passed c t → t.read r = s c)
    {x w : Term} (h : Puts passed x w) : w.read r = x.read s := by
  induction h with
  | arg p => rw [Term.read]; exact same _ _ p
  | @over f xs ws len _ ih =>
    rw [Term.read, Term.read]
    congr 1
    apply List.ext_getElem
    · simpa using len
    · intro i h1 h2
      simp only [List.getElem_map]
      exact ih i (by simpa using h2)
  | ite _ _ _ hc hx hy => rw [Term.read, Term.read, hc, hx, hy]

/-- `image` in Asked.pia with the notes of Inlined.pia: term w says value v of a
function's code, where what a call gives is said by the term x of a row of the
function called (`row p x`), with what the call passes, `actuals p c`, in the
place of the constant c for a parameter. What it passes may be what another call
gives. -/
inductive Gives (code : Nat → Step) (param : Nat → Prop) (actual : Nat → Term) (row : Nat → Term → Prop)
    (actuals : Nat → Nat → Nat) : Nat → Term → Prop where
  | arg {p : Nat} : param p → Gives code param actual row actuals p (actual p)
  | made {v : Nat} {f : List Val → Val} {args : List Nat} {ts : List Term} : code v = .made f args →
      (len : ts.length = args.length) →
      (∀ i (h : i < args.length), Gives code param actual row actuals args[i] (ts[i]'(len ▸ h))) →
      Gives code param actual row actuals v (.over f ts)
  | call {p : Nat} {x w : Term} {passed : Nat → Term → Prop} : row p x → Puts passed x w →
      (∀ c t, passed c t → Gives code param actual row actuals (actuals p c) t) → Gives code param actual row actuals p w

/-- Such a term is what the value is, where each row is true of the call: it says
what the call gave, of what it was passed. -/
theorem inlined_sound {code : Nat → Step} {param : Nat → Prop} {actual : Nat → Term} {row : Nat → Term → Prop}
    {actuals : Nat → Nat → Nat} {env : Nat → Val} {r : Nat → Val} (ran : Ran code env)
    (args : ∀ p, param p → (actual p).read r = env p)
    (rows : ∀ p x, row p x → env p = x.read fun c => env (actuals p c)) {v : Nat} {w : Term}
    (h : Gives code param actual row actuals v w) : w.read r = env v := by
  induction h with
  | arg p => exact args _ p
  | @made v f as ts hc len _ ih =>
    have hr := ran v
    rw [hc] at hr
    rw [Term.read, hr]
    congr 1
    apply List.ext_getElem
    · simpa using len
    · intro i h1 h2
      simp only [List.getElem_map]
      exact ih i (by simpa using h2)
  | call hr put _ ih => rw [rows _ _ hr]; exact put_sound ih put

/-- `set_amid` in Inlined.pia: a call in the body of a quantifier whose variable
is the constant b. The note is one term w, and it says what the call gives of each
value z of the variable: what the call passes is read with b as z, and the row has
terms of its parameters alone. So a claim of every z may have w for the call. -/
theorem put_under {passed : Nat → Term → Prop} {r : Nat → Val} {b : Nat} {given : Val → Val} {s : Val → Nat → Val}
    {x w : Term} (h : Puts passed x w) (row : ∀ z, given z = x.read (s z))
    (same : ∀ z c t, passed c t → (t.read fun i => if i = b then z else r i) = s z c) (p : Val → Prop) :
    (∀ z, p (w.read fun i => if i = b then z else r i)) ↔ ∀ z, p (given z) := by
  have each : ∀ z, (w.read fun i => if i = b then z else r i) = given z :=
    fun z => by rw [row z]; exact put_sound (same z) h
  simp only [each]

/-- `unbound`: a row with a variable of its own by that name would take the
quantifier's for it, and say another thing of each z. -/
theorem unbound_needed : ∃ (x : Term) (r : Nat → Val) (b : Nat) (z : Val),
    (x.read fun i => if i = b then z else r i) ≠ x.read r :=
  ⟨.const 0, fun _ => .num 0, 0, .num 1, by simp [Term.read]⟩

/-- `either` in Returns.pia: a row of a function with a `requires` chooses between
the term of its code and its name's. Each is what the function gives, so the row
is right whatever it asks. -/
theorem either_right {r : Nat → Val} {c x y : Term} {v : Val} (one : x.read r = v) (two : y.read r = v) :
    (Term.ite c x y).read r = v := by
  simp [Term.read, one, two]

/-- What the call passes has to be there: the term of the function called is over
its own constants, which say nothing of the caller's. -/
theorem passed_needed : ∃ (x : Term) (r s : Nat → Val), x.read r ≠ x.read s :=
  ⟨.const 0, fun _ => .num 0, fun _ => .num 1, by simp [Term.read]⟩

/-! ### The goal -/

/-- What a goal asks for: `leaf` is one of its parts. With `under` it negates an
`implies` of the first, whose second is what the other negates. -/
inductive Ask where
  | leaf : Prop → Ask
  | both : Ask → Ask → Ask
  | under : Ask → Ask → Ask

def Ask.holds : Ask → Prop
  | .leaf p => p
  | .both a b => a.holds ∧ b.holds
  | .under a b => ¬(a.holds → ¬b.holds)

/-- `only` in Raised.pia: each part is true, a condition of a branch that is
taken, or the negation of the claim. That an element of a buffer is in its type's
range is one that is true (`elements_right`). -/
def Only (taken : Prop → Prop) (claim : Prop) : Ask → Prop
  | .leaf p => p = True ∨ taken p ∨ p = ¬claim
  | .both a b => Only taken claim a ∧ Only taken claim b
  | .under a b => Only taken claim a ∧ Only taken claim b

/-- A goal is proved when no reading of the constants has the facts and what it
asks. Then the claim holds where the code gets to: the facts do, and so does each
condition on the way. In a loop a world is one iteration, and `taken` has the
bounds of its variable, its condition, and the constant that is true when the
iteration is reached, which no value reads. -/
theorem met_sound {World : Type} {facts : World → Prop} {taken : World → Prop → Prop} {claim : World → Prop}
    {ask : World → Ask} (met : ∀ w, Only (taken w) (claim w) (ask w)) (proved : ∀ w, ¬(facts w ∧ (ask w).holds))
    (w : World) (hf : facts w) (ht : ∀ p, taken w p → p) : claim w := by
  apply Classical.byContradiction
  intro hn
  have all : ∀ a, Only (taken w) (claim w) a → a.holds := by
    intro a
    induction a with
    | leaf p =>
      intro h
      rcases h with h | h | h
      · rw [Ask.holds, h]; trivial
      · exact ht p h
      · rw [Ask.holds, h]; exact hn
    | both a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
    | under a b iha ihb => intro h g; exact g (iha h.1) (ihb h.2)
  exact proved w ⟨hf, all _ (met w)⟩

/-- One more part, and a goal may be proved whose claim is false. -/
theorem only_needed : ∃ (claim extra : Prop), ¬(Ask.both (.leaf extra) (.leaf ¬claim)).holds ∧ ¬claim :=
  ⟨False, False, fun h => h.1, id⟩

/-- What an `implies` says first has to be true too: where it is not, the goal has
no answer and says nothing of the claim. -/
theorem under_needed : ∃ (claim extra : Prop), ¬(Ask.under (.leaf extra) (.leaf ¬claim)).holds ∧ ¬claim :=
  ⟨False, False, fun h => h fun e => e.elim, id⟩

/-- `larger` in Larger.pia: the larger of two numbers with no sign is at least each,
and at most their sum in w bits, where the first is, which is where that does not
wrap. -/
theorem larger_right (w p q : Nat) (_ : p < 2 ^ w) (hq : q < 2 ^ w) :
    let r := if q ≤ p then p else q
    p ≤ r ∧ q ≤ r ∧ (p ≤ (p + q) % 2 ^ w → r ≤ (p + q) % 2 ^ w) := by
  intro r
  have hr : r = if q ≤ p then p else q := rfl
  by_cases h : q ≤ p <;> simp only [h, ite_true, ite_false] at hr <;> rw [hr]
  · exact ⟨Nat.le_refl p, h, id⟩
  · refine ⟨by omega, Nat.le_refl q, fun hs => ?_⟩
    by_cases k : p + q < 2 ^ w
    · rw [Nat.mod_eq_of_lt k]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
      omega

/-- `is_either` there: with a sign or not, the larger is at most one of the two. -/
theorem one_of_right (p q : Int) :
    let r := if q ≤ p then p else q
    p ≤ r ∧ q ≤ r ∧ (r ≤ p ∨ r ≤ q) := by
  intro r
  have hr : r = if q ≤ p then p else q := rfl
  by_cases h : q ≤ p <;> simp only [h, ite_true, ite_false] at hr <;> rw [hr]
  · exact ⟨Int.le_refl p, h, .inl (Int.le_refl p)⟩
  · exact ⟨by omega, Int.le_refl q, .inr (Int.le_refl q)⟩

/-- Of numbers with a sign the sum will not do: the larger of -1 and 5 is more than their
sum, which is at least the first. -/
theorem larger_needed : ∃ p q : Int, p ≤ p + q ∧ ¬(if q ≤ p then p else q) ≤ p + q :=
  ⟨-1, 5, by decide, by decide⟩

end Pia.Raised
