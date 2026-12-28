/-! `Pia.Task.Deque` (#81, #986), over the runs of Desk.lean: however many workers
take and steal, and whichever way their steps meet, each task that is put in a
deque is taken by one of them at most, in the order that they were put, and what
a worker takes is a task that was put.

`Deque` has the steps that matter on one deque. A `Fill` is a call that writes
tasks at the back, which only the owner makes: `push`, or a `steal` that moves
tasks to it. A `Claim` is one that takes them from the front, with a swap of the
count of those taken. `DequeRun` is a program that uses any number of deques by
such calls, and `DequeOp.fits` says which steps a call may take. DequeCalls.lean
and StealCalls.lean check those of the compiled functions.

The ring is what makes it hard: a slot is used again, so a worker may read one
while the owner writes the task that comes 256 later. The owner does so only
when it has seen that the task in the slot was taken, so then the worker's swap
fails. That is `Deque.read_right`. -/
namespace Rc11

/-- One deque, whose words start at `o`: the count taken, the count put 16 words on,
and the ring from 32 on. -/
structure Deque (G : Graph) (o : Nat) where
  Fill : Type
  /-- The count put that it saw, the count taken, how many tasks it writes and which. -/
  base : Fill → Nat
  front : Fill → Nat
  size : Fill → Nat
  task : Fill → Nat → Nat
  sawBase : Fill → G.E
  sawFront : Fill → G.E
  slot : Fill → Nat → G.E
  base_act : ∀ f, G.act (sawBase f) = .load .acquire (o + 16) (base f)
  front_act : ∀ f, G.act (sawFront f) = .load .acquire o (front f)
  slot_act : ∀ f i, i < size f →
    G.act (slot f i) = .store .relaxed (o + 32 + (base f + i) % 256) (task f i)
  room : ∀ f i, i < size f → base f + i < front f + 256
  small : ∀ f, size f ≤ 256
  /-- Whether it counts them as put. A `steal` that fails does not. -/
  done : Fill → Prop
  put : Fill → G.E
  put_act : ∀ f, done f → (G.act (put f)).writes = some (o + 16, base f + size f) ∧
    (G.act (put f)).releases
  front_slot : ∀ f i, i < size f → G.hb (sawFront f) (slot f i)
  slot_put : ∀ f i, done f → i < size f → G.hb (slot f i) (put f)
  base_put : ∀ f, done f → G.hb (sawBase f) (put f)
  /-- One fill comes after the other, as they are the owner's. -/
  Before : Fill → Fill → Prop
  one_first : ∀ f g, f = g ∨ Before f g ∨ Before g f
  before_base : ∀ f g, Before f g → done f → G.hb (put f) (sawBase g)
  before_slot : ∀ f g i j, Before f g → i < size f → j < size g → G.hb (slot f i) (slot g j)
  only_puts : ∀ e x, (G.act e).writes = some (o + 16, x) → e = G.first (o + 16) ∨ ∃ f, done f ∧ e = put f
  only_slots : ∀ e r x, r < 256 → (G.act e).writes = some (o + 32 + r, x) →
    e = G.first (o + 32 + r) ∨ ∃ f i, i < size f ∧ e = slot f i
  Claim : Type
  /-- It takes those from `lo` up to `hi`, and `got` is what it read of each. -/
  lo : Claim → Nat
  hi : Claim → Nat
  got : Claim → Nat → Nat
  most : Claim → Nat
  some_taken : ∀ c, lo c < hi c ∧ hi c ≤ most c
  sawPut : Claim → G.E
  look : Claim → Nat → G.E
  swap : Claim → G.E
  saw_act : ∀ c, G.act (sawPut c) = .load .acquire (o + 16) (most c)
  look_act : ∀ c j, lo c ≤ j → j < hi c →
    G.act (look c j) = .load .acquire (o + 32 + j % 256) (got c j)
  swap_act : ∀ c, G.act (swap c) = .swap .acq_rel o (lo c) (hi c)
  saw_look : ∀ c j, lo c ≤ j → j < hi c → G.hb (sawPut c) (look c j)
  look_swap : ∀ c j, lo c ≤ j → j < hi c → G.hb (look c j) (swap c)
  only_swaps : ∀ e x, (G.act e).writes = some (o, x) → e = G.first o ∨ ∃ c, e = swap c

namespace Deque
variable {G : Graph} {o : Nat} (D : Deque G o)

theorem swap_pos (c) : G.pos (D.swap c) = G.pos (G.rf (D.swap c)) + 1 :=
  G.atomic _ _ _ _ _ (D.swap_act c)

/-- What a claim saw is the first count, 0, or that of the claim just before it. -/
theorem swap_from (c) : (D.lo c = 0 ∧ G.pos (D.swap c) = 1) ∨
    ∃ d, G.pos (D.swap c) = G.pos (D.swap d) + 1 ∧ D.hi d = D.lo c ∧ G.hb (D.swap d) (D.swap c) := by
  have p := D.swap_pos c
  have r := G.rf_val (D.swap c) (o, D.lo c) (by simp [D.swap_act, Act.reads])
  rcases D.only_swaps _ _ r with f | ⟨d, f⟩
  · rw [f] at p r
    simp [G.first_act, Act.writes] at r
    exact .inl ⟨r.symm, by rw [p, G.pos_first]⟩
  · refine .inr ⟨d, by rw [p, f], ?_, ?_⟩
    · rw [f] at r; simpa [D.swap_act, Act.writes] using r
    · exact G.sync _ _ (by simp [D.swap_act, Act.acquires]) (by simp [D.swap_act, Act.releases])
        (by rw [f]; exact .self)

theorem swap_inj {c d} (h : G.pos (D.swap c) = G.pos (D.swap d)) : D.swap c = D.swap d :=
  G.pos_inj _ _ o _ _ (by rw [D.swap_act]; rfl) (by rw [D.swap_act]; rfl) h

/-- Claims come one after the other, each from where the one before it ended or on. -/
theorem claims (n : Nat) : ∀ c d, G.pos (D.swap d) = n → G.pos (D.swap c) < n →
    D.hi c ≤ D.lo d ∧ G.hb (D.swap c) (D.swap d) := by
  induction n with
  | zero => intro c d _ h; omega
  | succ n ih =>
    intro c d e h
    rcases D.swap_from d with ⟨_, p⟩ | ⟨b, p, v, s⟩
    · have := D.swap_pos c; omega
    · by_cases q : G.pos (D.swap c) = n
      · have w := D.swap_inj (c := c) (d := b) (by omega)
        refine ⟨?_, w ▸ s⟩
        have a := D.swap_act c
        rw [w, D.swap_act b] at a
        simp only [Act.swap.injEq] at a
        omega
      · have ⟨l, t⟩ := ih c b (by omega) (by omega)
        have := (D.some_taken b).1
        exact ⟨by omega, G.trans t s⟩

/-- No two claims take the same task. -/
theorem taken_once {c d j} (hc : D.lo c ≤ j ∧ j < D.hi c) (hd : D.lo d ≤ j ∧ j < D.hi d) :
    D.swap c = D.swap d := by
  rcases Nat.lt_trichotomy (G.pos (D.swap c)) (G.pos (D.swap d)) with h | h | h
  · have := (D.claims _ c d rfl h).1; omega
  · exact D.swap_inj h
  · have := (D.claims _ d c rfl h).1; omega

/-- None is passed over: what comes before a task that was taken was taken too. -/
theorem none_skipped (n : Nat) : ∀ c j, G.pos (D.swap c) = n → j < D.hi c →
    ∃ d, D.lo d ≤ j ∧ j < D.hi d := by
  induction n with
  | zero => intro c _ e; have := D.swap_pos c; omega
  | succ n ih =>
    intro c j e h
    by_cases l : D.lo c ≤ j
    · exact ⟨c, l, h⟩
    · rcases D.swap_from c with ⟨z, _⟩ | ⟨b, p, v, _⟩
      · omega
      · exact ih b j (by omega) (by omega)

theorem put_pos {f} (h : D.done f) : 0 < G.pos (D.put f) := by
  have a := (D.put_act f h).1
  have := G.write_write (G.first (o + 16)) (D.put f) (o + 16) 0 _
    (by simp [G.first_act, Act.writes]) a
  rw [G.pos_first] at this
  refine this (G.first_hb _ _ fun u e => ?_)
  -- The first write does not release, and a put does.
  have r := (D.put_act f h).2
  rw [e, G.first_act] at r
  exact r

theorem put_inj {f g} (hf : D.done f) (hg : D.done g) (h : G.pos (D.put f) = G.pos (D.put g)) :
    D.put f = D.put g :=
  G.pos_inj _ _ (o + 16) _ _ (D.put_act f hf).1 (D.put_act g hg).1 h

/-- The count that a fill saw is 0, or what an earlier fill put. -/
theorem base_from (g) : (D.base g = 0 ∧ G.rf (D.sawBase g) = G.first (o + 16)) ∨
    ∃ f, D.done f ∧ G.rf (D.sawBase g) = D.put f ∧ D.base g = D.base f + D.size f := by
  have r := G.rf_val (D.sawBase g) (o + 16, D.base g) (by simp [D.base_act, Act.reads])
  rcases D.only_puts _ _ r with f | ⟨f, d, f'⟩
  · rw [f] at r; simp [G.first_act, Act.writes] at r; exact .inl ⟨r.symm, f⟩
  · rw [f', (D.put_act f d).1] at r; simp at r; exact .inr ⟨f, d, f', r.symm⟩

theorem base_reads (g) : (G.act (D.sawBase g)).reads = some (o + 16, D.base g) := by
  simp [D.base_act, Act.reads]

/-- The count put only grows. -/
theorem put_grows (n : Nat) : ∀ f g, D.done f → D.done g → G.pos (D.put g) = n →
    G.pos (D.put f) ≤ n → D.base f + D.size f ≤ D.base g + D.size g := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f g hf hg e h
    have af := (D.put_act f hf).1
    have ag := (D.put_act g hg).1
    by_cases q : G.pos (D.put f) = n
    · rw [D.put_inj hf hg (by omega), ag] at af
      simp at af; omega
    · have b : D.Before f g := by
        rcases D.one_first f g with rfl | b | b
        · omega
        · exact b
        · have := G.write_write _ _ _ _ _ ag af (G.trans (D.before_base _ _ b hg) (D.base_put f hf))
          omega
      have l := G.write_read _ _ _ _ _ af (D.base_reads g) (D.before_base _ _ b hf)
      have m := G.read_write _ _ _ _ _ (D.base_reads g) ag (D.base_put g hg)
      rcases D.base_from g with ⟨_, z⟩ | ⟨k, hk, z, v⟩
      · rw [z, G.pos_first] at l; have := D.put_pos hf; omega
      · rw [z] at l m
        have := ih _ (by omega) f k hf hk rfl l
        omega

/-- A fill starts from where each earlier one that counts ended, or on. -/
theorem fills {f g} (b : D.Before f g) (hf : D.done f) : D.base f + D.size f ≤ D.base g := by
  have l := G.write_read _ _ _ _ _ (D.put_act f hf).1 (D.base_reads g) (D.before_base _ _ b hf)
  rcases D.base_from g with ⟨_, z⟩ | ⟨k, hk, z, v⟩
  · rw [z, G.pos_first] at l; have := D.put_pos hf; omega
  · rw [z] at l
    have := D.put_grows _ f k hf hk rfl l
    omega

/-- No two fills put a task in the same place. -/
theorem put_once {f g j} (hf : D.done f) (hg : D.done g)
    (jf : D.base f ≤ j ∧ j < D.base f + D.size f) (jg : D.base g ≤ j ∧ j < D.base g + D.size g) :
    f = g := by
  rcases D.one_first f g with h | h | h
  · exact h
  · have := D.fills h hf; omega
  · have := D.fills h hg; omega

/-- Each place below a count that was put has a task, put by then. -/
theorem filled (n : Nat) : ∀ g j, D.done g → G.pos (D.put g) = n → j < D.base g + D.size g →
    ∃ f, D.done f ∧ D.base f ≤ j ∧ j < D.base f + D.size f ∧
      (D.put f = D.put g ∨ G.hb (D.put f) (D.put g)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro g j hg e h
    by_cases l : D.base g ≤ j
    · exact ⟨g, hg, l, h, .inl rfl⟩
    · rcases D.base_from g with ⟨_, _⟩ | ⟨k, hk, z, v⟩
      · omega
      · have m := G.read_write _ _ _ _ _ (D.base_reads g) (D.put_act g hg).1 (D.base_put g hg)
        rw [z] at m
        have s : G.hb (D.put k) (D.put g) := by
          refine G.trans (G.sync (D.sawBase g) _ (by simp [D.base_act, Act.acquires])
            (D.put_act k hk).2 ?_) (D.base_put g hg)
          rw [z]; exact .self
        have ⟨f, hf, a, b, w⟩ := ih _ (by omega) k j hk rfl (by omega)
        refine ⟨f, hf, a, b, .inr ?_⟩
        rcases w with w | w
        · rw [w]; exact s
        · exact G.trans w s

/-- What a claim read of a place is the task that was put there, though the owner may
be writing another in its slot. -/
theorem read_right {c j} (l : D.lo c ≤ j) (h : j < D.hi c) :
    ∃ f, D.done f ∧ D.base f ≤ j ∧ j < D.base f + D.size f ∧
      D.got c j = D.task f (j - D.base f) ∧ G.hb (D.put f) (D.sawPut c) := by
  have m := (D.some_taken c).2
  -- The count that it saw was put, so the task's fill comes before it.
  have r := G.rf_val (D.sawPut c) (o + 16, D.most c) (by simp [D.saw_act, Act.reads])
  have ⟨g, hg, z⟩ : ∃ g, D.done g ∧ G.rf (D.sawPut c) = D.put g := by
    rcases D.only_puts _ _ r with z | z
    · rw [z] at r; simp [G.first_act, Act.writes] at r; omega
    · exact z
  rw [z, (D.put_act g hg).1] at r
  simp at r
  have s : G.hb (D.put g) (D.sawPut c) :=
    G.sync _ _ (by simp [D.saw_act, Act.acquires]) (D.put_act g hg).2 (by rw [z]; exact .self)
  have ⟨f, hf, a, b, w⟩ := D.filled _ g j hg rfl (by omega)
  have s : G.hb (D.put f) (D.sawPut c) := by
    rcases w with w | w
    · rw [w]; exact s
    · exact G.trans w s
  refine ⟨f, hf, a, b, ?_, s⟩
  -- So it read that task, or one written to the slot after it.
  have i : j - D.base f < D.size f := by omega
  have wf := D.slot_act f _ i
  rw [show D.base f + (j - D.base f) = j by omega] at wf
  have rc := D.look_act c j l h
  have p := G.write_read (D.slot f (j - D.base f)) (D.look c j) (o + 32 + j % 256) _ _
    (by rw [wf]; rfl) (by rw [rc]; rfl)
    (G.trans (D.slot_put f _ hf i) (G.trans s (D.saw_look c j l h)))
  have v := G.rf_val (D.look c j) (o + 32 + j % 256, D.got c j) (by simp [rc, Act.reads])
  rcases D.only_slots _ _ _ (Nat.mod_lt _ (by omega)) v with q | ⟨g, k, hk, q⟩
  · -- Not the 0 that was there first.
    rw [q, G.pos_first] at p
    have := G.write_write (G.first (o + 32 + j % 256)) (D.slot f (j - D.base f)) (o + 32 + j % 256) 0 _
      (by simp [G.first_act, Act.writes]) (by rw [wf]; rfl) (G.first_hb _ _ fun u e => by
        have x := D.front_slot f _ i
        rw [e] at x
        refine G.irrefl _ (G.trans x (G.first_hb u (D.sawFront f) fun u e => ?_))
        have y := D.front_act f
        rw [e, G.first_act] at y; cases y)
    omega
  · have vq := v
    rw [q, D.slot_act g k hk] at vq
    simp only [Act.writes, Option.some.injEq, Prod.mk.injEq] at vq
    have ⟨same, vq⟩ := vq
    have near := D.small g
    have nearf := D.small f
    by_cases e : D.base g + k = j
    · -- The same place: only one fill has it.
      have fg : f = g := by
        rcases D.one_first f g with x | x | x
        · exact x
        · have := D.fills x hf; omega
        · -- A fill before it that did not count wrote there: not what was read.
          have := G.write_write _ _ (o + 32 + j % 256) _ _
            (by rw [D.slot_act g k hk, e]; rfl) (by rw [wf]; rfl) (D.before_slot _ _ _ _ x hk i)
          rw [q] at p; omega
      subst fg
      rw [show j - D.base f = k by omega]; exact vq.symm
    · exfalso
      rcases Nat.lt_or_ge j (D.base g + k) with x | x
      · -- A later task in the slot: the owner had seen that this one was taken.
        have rm := D.room g k hk
        have fr := G.rf_val (D.sawFront g) (o, D.front g) (by simp [D.front_act, Act.reads])
        rcases D.only_swaps _ _ fr with u | ⟨d, u⟩
        · rw [u] at fr; simp [G.first_act, Act.writes] at fr; omega
        · rw [u] at fr; simp [D.swap_act, Act.writes] at fr
          have sd : G.hb (D.swap d) (D.sawFront g) :=
            G.sync _ _ (by simp [D.front_act, Act.acquires]) (by simp [D.swap_act, Act.releases])
              (by rw [u]; exact .self)
          have cd : D.swap c = D.swap d ∨ G.hb (D.swap c) (D.swap d) := by
            rcases Nat.lt_trichotomy (G.pos (D.swap c)) (G.pos (D.swap d)) with y | y | y
            · exact .inr (D.claims _ c d rfl y).2
            · exact .inl (D.swap_inj y)
            · have := (D.claims _ d c rfl y).1; omega
          have cg : G.hb (D.swap c) (D.sawFront g) := by
            rcases cd with y | y
            · rw [y]; exact sd
            · exact G.trans y sd
          have := G.read_write (D.look c j) (D.slot g k) (o + 32 + j % 256) _ _
            (by rw [rc]; rfl) (by rw [D.slot_act g k hk, ← same]; rfl)
            (G.trans (D.look_swap c j l h) (G.trans cg (D.front_slot g k hk)))
          rw [q] at this; omega
      · -- An earlier one: its fill came first, so the task was written over it.
        have x : D.base g + k + 256 ≤ j := by omega
        have gf : D.Before g f := by
          rcases D.one_first f g with y | y | y
          · subst y; omega
          · have := D.fills y hf; omega
          · exact y
        have := G.write_write _ _ (o + 32 + j % 256) _ _
          (by rw [D.slot_act g k hk, ← same]; rfl) (by rw [wf]; rfl) (D.before_slot _ _ _ _ gf hk i)
        rw [q] at p; omega

end Deque
/-! The code -/

/-- The word `w` of a call, whose first deque starts at `a` and whose second at `b`.
The list of a call's steps numbers the words of the second after the 288 of the
first. -/
def place (a b w : Nat) : Nat := if w < 288 then a + w else b + (w - 288)

def Act.on (a b : Nat) : Act → Act
  | load o w v => load o (place a b w) v
  | store o w v => store o (place a b w) v
  | swap o w old new => swap o (place a b w) old new
  | use x => use x
  | other => other

/-- What a call does. `b` is the count put and `g` the count taken of the deque that
it fills, `t` and `h` those of the one it takes from, and `x` or `xs` the tasks. -/
inductive DequeOp
  | idle
  | push (b g x : Nat)
  | take (t h x : Nat)
  | steal (t h b g : Nat) (xs : List Nat) (won : Bool)
deriving DecidableEq

/-- A `steal` reads each task and writes it to its own ring. -/
def moves (h b : Nat) : List Nat → List Act
  | [] => []
  | x :: xs => .load .acquire (32 + h % 256) x ::
      .store .relaxed (320 + b % 256) x :: moves (h + 1) (b + 1) xs

def DequeOp.fits : DequeOp → List Act → Prop
  | idle, l => ∀ a ∈ l, a.writes = none
  | push b g x, l => b < g + 256 ∧
      l = [.load .acquire 16 b, .load .acquire 0 g, .store .relaxed (32 + b % 256) x,
        .store .seq_cst 16 (b + 1)]
  | take t h x, l => h < t ∧
      (∀ a ∈ l.tail.dropLast.dropLast, a.writes = none) ∧
      l = .load .acquire 16 t :: (l.tail.dropLast.dropLast ++
        [.load .acquire (32 + h % 256) x, .swap .acq_rel 0 h (h + 1)])
  | steal t h b g xs won, l =>
      0 < xs.length ∧ xs.length ≤ 256 ∧ h + xs.length ≤ t ∧ b + xs.length ≤ g + 256 ∧
      l = [.load .acquire 16 t, .load .acquire 0 h, .load .acquire 304 b, .load .acquire 288 g] ++
        (moves h b xs ++ l.drop (4 + 2 * xs.length)) ∧
      if won then l.drop (4 + 2 * xs.length) =
        [.swap .acq_rel 0 h (h + xs.length), .store .release 304 (b + xs.length)]
      else ∀ a ∈ l.drop (4 + 2 * xs.length), a.writes = none

instance (o : DequeOp) (l : List Act) : Decidable (o.fits l) := by
  cases o <;> (simp only [DequeOp.fits]; infer_instance)

theorem moves_length (xs) : ∀ h b, (moves h b xs).length = 2 * xs.length := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro h b; simp [moves, ih]; omega

theorem moves_look (xs : List Nat) : ∀ h b i x, xs[i]? = some x →
    (moves h b xs)[2 * i]? = some (.load .acquire (32 + (h + i) % 256) x) := by
  induction xs with
  | nil => intro _ _ _ _ h; simp at h
  | cons y xs ih =>
    intro h b i x e
    cases i with
    | zero => simp at e; simp [moves, e]
    | succ i =>
      have := ih (h + 1) (b + 1) i x (by simpa using e)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      simp only [moves, List.getElem?_cons_succ, this]
      rw [show h + 1 + i = h + (i + 1) by omega]

theorem moves_slot (xs : List Nat) : ∀ h b i x, xs[i]? = some x →
    (moves h b xs)[2 * i + 1]? = some (.store .relaxed (320 + (b + i) % 256) x) := by
  induction xs with
  | nil => intro _ _ _ _ h; simp at h
  | cons y xs ih =>
    intro h b i x e
    cases i with
    | zero => simp at e; simp [moves, e]
    | succ i =>
      have := ih (h + 1) (b + 1) i x (by simpa using e)
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]
      simp only [moves, List.getElem?_cons_succ, this]
      rw [show b + 1 + i = b + (i + 1) by omega]

/-- The steps of a `take` that got a task. -/
theorem take_steps {t h x l} (f : (DequeOp.take t h x).fits l) :
    3 ≤ l.length ∧ l[0]? = some (.load .acquire 16 t) ∧
    l[l.length - 2]? = some (.load .acquire (32 + h % 256) x) ∧
    l[l.length - 1]? = some (.swap .acq_rel 0 h (h + 1)) ∧
    ∀ i a, l[i]? = some a → a.writes ≠ none → i = l.length - 1 := by
  obtain ⟨_, n, e⟩ := f
  generalize l.tail.dropLast.dropLast = m at n e
  subst e
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · rw [show (_ :: (m ++ [_, _]) : List Act).length - 2 = m.length + 1 by simp]
    simp
  · rw [show (_ :: (m ++ [_, _]) : List Act).length - 1 = m.length + 1 + 1 by simp]
    simp
  · intro i a q w
    simp only [List.length_cons, List.length_append, List.length_nil]
    rcases i with _ | i
    · simp at q; subst q; exact absurd rfl w
    · simp only [List.getElem?_cons_succ] at q
      rcases Nat.lt_or_ge i m.length with u | u
      · rw [List.getElem?_append_left u] at q
        exact absurd (n a (List.mem_of_getElem? q)) w
      · rw [List.getElem?_append_right u] at q
        rcases k : i - m.length with _ | _ | k
        · rw [k] at q; simp at q; subst q; exact absurd rfl w
        · omega
        · rw [k] at q; simp at q

/-- The steps of a `steal` that found some tasks. -/
theorem steal_steps {t h b g xs won l} (f : (DequeOp.steal t h b g xs won).fits l) :
    l[0]? = some (.load .acquire 16 t) ∧
    l[2]? = some (.load .acquire 304 b) ∧ l[3]? = some (.load .acquire 288 g) ∧
    (∀ i x, xs[i]? = some x → l[4 + 2 * i]? = some (.load .acquire (32 + (h + i) % 256) x) ∧
      l[5 + 2 * i]? = some (.store .relaxed (320 + (b + i) % 256) x)) ∧
    (won = true → l.length = 6 + 2 * xs.length ∧
      l[4 + 2 * xs.length]? = some (.swap .acq_rel 0 h (h + xs.length)) ∧
      l[5 + 2 * xs.length]? = some (.store .release 304 (b + xs.length))) ∧
    4 + 2 * xs.length ≤ l.length ∧
    ∀ i a, l[i]? = some a → a.writes ≠ none →
      (∃ k, k < xs.length ∧ i = 5 + 2 * k) ∨
      (won = true ∧ (i = 4 + 2 * xs.length ∨ i = 5 + 2 * xs.length)) := by
  obtain ⟨_, _, _, _, e, r⟩ := f
  generalize l.drop (4 + 2 * xs.length) = m at e r
  subst e
  have len := moves_length xs h b
  have mid (i) (u : i < 2 * xs.length) :
      ([.load .acquire 16 t, .load .acquire 0 h, .load .acquire 304 b, .load .acquire 288 g] ++
        (moves h b xs ++ m) : List Act)[4 + i]? = (moves h b xs)[i]? := by
    rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    simp
  have last (i) :
      ([.load .acquire 16 t, .load .acquire 0 h, .load .acquire 304 b, .load .acquire 288 g] ++
        (moves h b xs ++ m) : List Act)[4 + 2 * xs.length + i]? = m[i]? := by
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 1; simp; omega
  refine ⟨by simp, by simp, by simp, ?_, ?_, by simp; omega, ?_⟩
  · intro i x q
    have u : i < xs.length := (List.getElem?_eq_some_iff.mp q).1
    exact ⟨by rw [mid _ (by omega)]; exact moves_look xs h b i x q,
      by rw [show 5 + 2 * i = 4 + (2 * i + 1) by omega, mid _ (by omega)]
         exact moves_slot xs h b i x q⟩
  · intro w
    simp only [w, ite_true] at r
    refine ⟨by simp [r, len]; omega, ?_, ?_⟩
    · have := last 0; rw [r] at this; simpa [r] using this
    · have := last 1; rw [r] at this
      rw [show 5 + 2 * xs.length = 4 + 2 * xs.length + 1 by omega]; simpa [r] using this
  · intro i a q w
    rcases Nat.lt_or_ge i 4 with u | u
    · exfalso
      rcases i with _ | _ | _ | _ | i <;>
        first | omega | (simp at q; subst q; exact w rfl)
    · obtain ⟨i, rfl⟩ : ∃ k, i = 4 + k := ⟨i - 4, by omega⟩
      rcases Nat.lt_or_ge i (2 * xs.length) with v | v
      · rw [mid _ v] at q
        obtain ⟨k, y⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
        have kl : k < xs.length := by omega
        rcases y with rfl | rfl
        · rw [moves_look xs h b k _ (List.getElem?_eq_getElem kl)] at q
          simp at q; subst q; exact absurd rfl w
        · exact .inl ⟨k, kl, by omega⟩
      · obtain ⟨i, rfl⟩ : ∃ k, i = 2 * xs.length + k := ⟨i - 2 * xs.length, by omega⟩
        rw [← Nat.add_assoc, last] at q
        cases won with
        | false =>
          exact absurd (r a (List.mem_of_getElem? q)) w
        | true =>
          simp only [ite_true] at r
          rw [r] at q
          rcases i with _ | _ | i
          · exact .inr ⟨rfl, .inl (by omega)⟩
          · exact .inr ⟨rfl, .inr (by omega)⟩
          · simp at q

/-- Whether such a call, given deques `a` and `b`, writes tasks in the ring of `d`. -/
def DequeOp.fills (a b d : Nat) : DequeOp → Prop
  | push _ _ _ => a = d
  | steal _ _ _ _ _ _ => b = d
  | _ => False

/-- Whether it takes tasks from `d`. -/
def DequeOp.claims (a d : Nat) : DequeOp → Prop
  | take _ _ _ => a = d
  | steal _ _ _ _ _ true => a = d
  | _ => False

/-- A run of a program, by any number of threads, that uses deques only by their
functions. The words of deque `d` are the 288 from `288 * d`. `own` is the deque that
a call is given first, and `to` the one that a `steal` moves tasks to. -/
structure DequeRun (G : Graph) where
  Call : Type
  op : Call → DequeOp
  own : Call → Nat
  to : Call → Nat
  trace : Call → List Act
  fits : ∀ c, (op c).fits (trace c)
  ev : Call → Nat → G.E
  ev_act : ∀ c i a, (trace c)[i]? = some a → G.act (ev c i) = a.on (288 * own c) (288 * to c)
  ev_one : ∀ c d i j, i < (trace c).length → j < (trace d).length → ev c i = ev d j → c = d
  po : ∀ c i j, i < j → j < (trace c).length → G.hb (ev c i) (ev c j)
  /-- Nothing else writes the words. -/
  words : ∀ e x, (G.act e).writes = some x →
    e = G.first x.1 ∨ ∃ c i, i < (trace c).length ∧ e = ev c i
  /-- Only the owner of a deque puts tasks in it, one call after the other. -/
  owner : ∀ c d k, (op c).fills (own c) (to c) k → (op d).fills (own d) (to d) k →
    c = d ∨ (∀ i j, i < (trace c).length → j < (trace d).length → G.hb (ev c i) (ev d j)) ∨
      ∀ i j, i < (trace d).length → j < (trace c).length → G.hb (ev d i) (ev c j)

namespace DequeRun
variable {G : Graph} (R : DequeRun G)

/-- `c` puts `x` in deque `d` as its task number `j`. -/
def Puts (c : R.Call) (d j x : Nat) : Prop :=
  match R.op c with
  | .push b _ y => R.own c = d ∧ j = b ∧ x = y
  | .steal _ _ b _ xs true => R.to c = d ∧ b ≤ j ∧ xs[j - b]? = some x
  | _ => False

/-- `c` takes `x` from deque `d`, where it was task number `j`. -/
def Takes (c : R.Call) (d j x : Nat) : Prop :=
  match R.op c with
  | .take _ h y => R.own c = d ∧ j = h ∧ x = y
  | .steal _ h _ _ xs true => R.own c = d ∧ h ≤ j ∧ xs[j - h]? = some x
  | _ => False

/-- What `Deque` asks of a call that fills deque `d`. -/
structure Filling (d : Nat) (c : R.Call) where
  base : Nat
  front : Nat
  xs : List Nat
  /-- Where its steps are: two loads, the tasks' stores, and that of the count. -/
  at0 : Nat
  slot : Nat → Nat
  put : Nat
  won : Prop
  base_act : G.act (R.ev c at0) = .load .acquire (288 * d + 16) base
  front_act : G.act (R.ev c (at0 + 1)) = .load .acquire (288 * d) front
  slot_act : ∀ i x, xs[i]? = some x →
    G.act (R.ev c (slot i)) = .store .relaxed (288 * d + 32 + (base + i) % 256) x
  room : base + xs.length ≤ front + 256
  small : xs.length ≤ 256
  put_act : won → (G.act (R.ev c put)).writes = some (288 * d + 16, base + xs.length) ∧
    (G.act (R.ev c put)).releases
  in_order : at0 + 1 < (R.trace c).length ∧
    (∀ i, i < xs.length → at0 + 1 < slot i ∧ slot i < (R.trace c).length ∧ (won → slot i < put)) ∧
    (won → at0 + 1 < put ∧ put < (R.trace c).length)
  puts : ∀ j x, R.Puts c d j x ↔ won ∧ base ≤ j ∧ xs[j - base]? = some x
  only_put : ∀ i x, i < (R.trace c).length →
    (G.act (R.ev c i)).writes = some (288 * d + 16, x) → won ∧ i = put
  only_slot : ∀ i r x, i < (R.trace c).length → r < 256 →
    (G.act (R.ev c i)).writes = some (288 * d + 32 + r, x) → ∃ k, k < xs.length ∧ i = slot k

theorem act_at {c i a} (h : (R.trace c)[i]? = some a) :
    G.act (R.ev c i) = a.on (288 * R.own c) (288 * R.to c) := R.ev_act c i a h

theorem place_own {a b w} (h : w < 288) : place a b w = a + w := by simp [place, h]
theorem place_to {a b w} (h : 288 ≤ w) : place a b w = b + (w - 288) := by
  simp [place, Nat.not_lt.mpr h]

/-- A step that writes, and the word and value: what `writes_of` says of each kind of call. -/
def Wrote (c : R.Call) (i w x : Nat) : Prop :=
  match R.op c with
  | .idle => False
  | .push b _ y => (i = 2 ∧ w = 288 * R.own c + 32 + b % 256 ∧ x = y) ∨
      (i = 3 ∧ w = 288 * R.own c + 16)
  | .take _ _ _ => i = (R.trace c).length - 1 ∧ w = 288 * R.own c
  | .steal _ _ b _ xs won =>
      (∃ k, k < xs.length ∧ i = 5 + 2 * k ∧ w = 288 * R.to c + 32 + (b + k) % 256) ∨
      (won = true ∧ i = 4 + 2 * xs.length ∧ w = 288 * R.own c) ∨
      (won = true ∧ i = 5 + 2 * xs.length ∧ w = 288 * R.to c + 16)

theorem writes_of {c i w x} (l : i < (R.trace c).length)
    (h : (G.act (R.ev c i)).writes = some (w, x)) : R.Wrote c i w x := by
  have q : (R.trace c)[i]? = some (R.trace c)[i] := List.getElem?_eq_getElem l
  generalize (R.trace c)[i] = a at q
  rw [R.act_at q] at h
  have n : a.writes ≠ none := by
    intro z; cases a <;> simp_all [Act.on, Act.writes]
  have f := R.fits c
  unfold Wrote
  cases o : R.op c with
  | idle => rw [o] at f; exact n (f a (List.mem_of_getElem? q))
  | push b g y =>
    rw [o] at f
    have m := Nat.mod_lt b (show 0 < 256 by omega)
    rw [f.2] at q
    rcases i with _ | _ | _ | _ | i
    · simp at q; subst q; exact absurd rfl n
    · simp at q; subst q; exact absurd rfl n
    · simp at q; subst q
      simp only [Act.on, Act.writes, Option.some.injEq, Prod.mk.injEq] at h
      rw [place_own (by omega)] at h
      exact .inl ⟨rfl, by omega, h.2.symm⟩
    · simp at q; subst q
      simp only [Act.on, Act.writes, Option.some.injEq, Prod.mk.injEq] at h
      rw [place_own (by omega)] at h
      exact .inr ⟨rfl, h.1.symm⟩
    · simp at q
  | take t k y =>
    rw [o] at f
    have ⟨_, _, _, a2, only⟩ := take_steps f
    have e := only i a q n
    rw [e, a2] at q; simp at q; subst q
    simp only [Act.on, Act.writes, Option.some.injEq, Prod.mk.injEq] at h
    rw [place_own (by omega)] at h
    exact ⟨e, by omega⟩
  | steal t k b g xs won =>
    rw [o] at f
    have ⟨_, _, _, mv, w, _, only⟩ := steal_steps f
    rcases only i a q n with ⟨j, u, e⟩ | ⟨y, e | e⟩
    · rw [e, (mv j _ (List.getElem?_eq_getElem u)).2] at q; simp at q; subst q
      simp only [Act.on, Act.writes, Option.some.injEq, Prod.mk.injEq] at h
      rw [place_to (by omega)] at h
      exact .inl ⟨j, u, e, by omega⟩
    · rw [e, (w y).2.1] at q; simp at q; subst q
      simp only [Act.on, Act.writes, Option.some.injEq, Prod.mk.injEq] at h
      rw [place_own (by omega)] at h
      exact .inr (.inl ⟨y, e, by omega⟩)
    · rw [e, (w y).2.2] at q; simp at q; subst q
      simp only [Act.on, Act.writes, Option.some.injEq, Prod.mk.injEq] at h
      rw [place_to (by omega)] at h
      exact .inr (.inr ⟨y, e, by omega⟩)

def filling {d c} (h : (R.op c).fills (R.own c) (R.to c) d) : R.Filling d c := by
  have f := R.fits c
  cases o : R.op c with
  | idle => rw [o] at h; exact h.elim
  | take t n x => rw [o] at h; exact h.elim
  | push b g x =>
    rw [o] at h f
    simp only [DequeOp.fills] at h
    subst h
    have e := f.2
    have at_ (i a) (q : (R.trace c)[i]? = some a) := R.act_at q
    have len : (R.trace c).length = 4 := by rw [e]; rfl
    have m := Nat.mod_lt b (show 0 < 256 by omega)
    refine
      { base := b, front := g, xs := [x], at0 := 0, slot := fun _ => 2, put := 3, won := True
        base_act := ?_, front_act := ?_, slot_act := ?_, room := ?_, small := by simp
        put_act := ?_, in_order := ?_, puts := ?_, only_put := ?_, only_slot := ?_ }
    · rw [at_ 0 _ (by rw [e]; rfl)]; simp [Act.on, place]
    · rw [at_ 1 _ (by rw [e]; rfl)]; simp [Act.on, place]
    · intro i y q
      rcases i with _ | i
      · simp at q; subst q
        rw [at_ 2 _ (by rw [e]; rfl)]
        simp only [Act.on]; rw [place_own (by omega)]; simp [Nat.add_assoc]
      · simp at q
    · have := f.1; simp; omega
    · intro _
      rw [at_ 3 _ (by rw [e]; rfl)]; simp [Act.on, place, Act.writes, Act.releases]
    · rw [len]; simp
    · intro j y
      simp only [Puts, o]
      constructor
      · rintro ⟨_, rfl, rfl⟩; simp
      · rintro ⟨_, l, q⟩
        rcases k : j - b with _ | k
        · rw [k] at q; simp at q; exact ⟨trivial, by omega, q.symm⟩
        · rw [k] at q; simp at q
    · intro i y l q
      have := R.writes_of l q
      simp only [Wrote, o] at this
      exact ⟨trivial, by omega⟩
    · intro i r y l _ q
      have := R.writes_of l q
      simp only [Wrote, o] at this
      exact ⟨0, by simp, by omega⟩
  | steal t n b g xs won =>
    rw [o] at h f
    simp only [DequeOp.fills] at h
    subst h
    have ⟨_, a2, a3, mv, w, ln, _⟩ := steal_steps f
    obtain ⟨p0, p1, _, p3, _, _⟩ := f
    refine
      { base := b, front := g, xs := xs, at0 := 2, slot := fun i => 5 + 2 * i
        put := 5 + 2 * xs.length, won := won = true
        base_act := ?_, front_act := ?_, slot_act := ?_, room := p3, small := p1
        put_act := ?_, in_order := ?_, puts := ?_, only_put := ?_, only_slot := ?_ }
    · rw [R.act_at a2]; simp [Act.on, place]
    · rw [R.act_at a3]; simp [Act.on, place]
    · intro i x q
      rw [R.act_at (mv i x q).2]
      simp only [Act.on]; rw [place_to (by omega)]
      rw [show 320 + (b + i) % 256 - 288 = 32 + (b + i) % 256 by omega, Nat.add_assoc]
    · intro y
      rw [R.act_at (w y).2.2]; simp [Act.on, place, Act.writes, Act.releases]
    · refine ⟨by omega, fun i u => ⟨by omega, ?_, fun _ => by omega⟩, fun y => ⟨by omega, ?_⟩⟩
      · have := (List.getElem?_eq_some_iff.mp (mv i _ (List.getElem?_eq_getElem u)).2).1
        exact this
      · have := (w y).1; omega
    · intro j x
      cases won <;> simp [Puts, o]
    · intro i y l q
      have := R.writes_of l q
      simp only [Wrote, o] at this
      rcases this with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨y, e, _⟩
      · omega
      · omega
      · exact ⟨y, e⟩
    · intro i r y l _ q
      have := R.writes_of l q
      simp only [Wrote, o] at this
      rcases this with ⟨k, u, e, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact ⟨k, u, e⟩
      · omega
      · omega

/-- What `Deque` asks of a call that takes from deque `d`. -/
structure Claiming (d : Nat) (c : R.Call) where
  most : Nat
  lo : Nat
  xs : List Nat
  look : Nat → Nat
  swap : Nat
  some_taken : 0 < xs.length ∧ lo + xs.length ≤ most
  saw_act : G.act (R.ev c 0) = .load .acquire (288 * d + 16) most
  look_act : ∀ i x, xs[i]? = some x →
    G.act (R.ev c (look i)) = .load .acquire (288 * d + 32 + (lo + i) % 256) x
  swap_act : G.act (R.ev c swap) = .swap .acq_rel (288 * d) lo (lo + xs.length)
  in_order : (∀ i, i < xs.length → 0 < look i ∧ look i < swap) ∧ swap < (R.trace c).length
  takes : ∀ j x, R.Takes c d j x ↔ lo ≤ j ∧ xs[j - lo]? = some x
  only_swap : ∀ i x, i < (R.trace c).length →
    (G.act (R.ev c i)).writes = some (288 * d, x) → i = swap

def claiming {d c} (h : (R.op c).claims (R.own c) d) : R.Claiming d c := by
  have f := R.fits c
  cases o : R.op c with
  | idle => rw [o] at h; exact h.elim
  | push b g x => rw [o] at h; exact h.elim
  | take t n x =>
    rw [o] at h f
    simp only [DequeOp.claims] at h
    subst h
    have ⟨len, a0, a1, a2, _⟩ := take_steps f
    have m := Nat.mod_lt n (show 0 < 256 by omega)
    refine
      { most := t, lo := n, xs := [x], look := fun _ => (R.trace c).length - 2
        swap := (R.trace c).length - 1, some_taken := ⟨by simp, f.1⟩
        saw_act := ?_, look_act := ?_, swap_act := ?_, in_order := ?_, takes := ?_, only_swap := ?_ }
    · rw [R.act_at a0]; simp [Act.on, place]
    · intro i y q
      rcases i with _ | i
      · simp at q; subst q
        rw [R.act_at a1]
        simp only [Act.on]; rw [place_own (by omega)]; simp [Nat.add_assoc]
      · simp at q
    · rw [R.act_at a2]; simp [Act.on, place]
    · exact ⟨fun _ _ => by omega, by omega⟩
    · intro j y
      simp only [Takes, o]
      constructor
      · rintro ⟨_, rfl, rfl⟩; simp
      · rintro ⟨l, q⟩
        rcases k : j - n with _ | k
        · rw [k] at q; simp at q; exact ⟨trivial, by omega, q.symm⟩
        · rw [k] at q; simp at q
    · intro i y l q
      have := R.writes_of l q
      simp only [Wrote, o] at this
      exact this.1
  | steal t n b g xs won =>
    rw [o] at h f
    cases won with
    | false => exact h.elim
    | true =>
      simp only [DequeOp.claims] at h
      subst h
      have ⟨a0, _, _, mv, w, _, _⟩ := steal_steps f
      obtain ⟨p0, _, p2, _, _, _⟩ := f
      have ⟨w0, w1, _⟩ := w rfl
      refine
        { most := t, lo := n, xs := xs, look := fun i => 4 + 2 * i
          swap := 4 + 2 * xs.length, some_taken := ⟨p0, p2⟩
          saw_act := ?_, look_act := ?_, swap_act := ?_, in_order := ?_, takes := ?_, only_swap := ?_ }
      · rw [R.act_at a0]; simp [Act.on, place]
      · intro i x q
        have m := Nat.mod_lt (n + i) (show 0 < 256 by omega)
        rw [R.act_at (mv i x q).1]
        simp only [Act.on]; rw [place_own (by omega)]; simp [Nat.add_assoc]
      · rw [R.act_at w1]; simp [Act.on, place]
      · exact ⟨fun _ _ => by omega, by omega⟩
      · intro j x; simp [Takes, o]
      · intro i y l q
        have := R.writes_of l q
        simp only [Wrote, o] at this
        rcases this with ⟨_, _, _, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _⟩
        · omega
        · exact e
        · omega

theorem ordered {c i j} (a : i ≤ j) (h : j < (R.trace c).length) {e} (q : G.hb (R.ev c j) e) :
    G.hb (R.ev c i) e := by
  rcases Nat.lt_or_eq_of_le a with l | rfl
  · exact G.trans (R.po c i j l h) q
  · exact q

/-- What writes a word of deque `d` is a call that takes from it or fills it. -/
theorem writer {c i d r x} (l : i < (R.trace c).length) (u : r < 288)
    (w : (G.act (R.ev c i)).writes = some (288 * d + r, x)) :
    (r = 0 ∧ (R.op c).claims (R.own c) d) ∨ (0 < r ∧ (R.op c).fills (R.own c) (R.to c) d) := by
  have h := R.writes_of l w
  unfold Wrote at h
  cases o : R.op c with
  | idle => rw [o] at h; exact h.elim
  | push b g y => rw [o] at h; simp only at h; exact .inr ⟨by omega, by simp only [DequeOp.fills]; omega⟩
  | take t k y => rw [o] at h; simp only at h; exact .inl ⟨by omega, by simp only [DequeOp.claims]; omega⟩
  | steal t k b g xs won =>
    rw [o] at h; simp only at h
    rcases h with ⟨_, _, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _⟩
    · exact .inr ⟨by omega, by simp only [DequeOp.fills]; omega⟩
    · exact .inl ⟨by omega, by simp only [DequeOp.claims]; omega⟩
    · exact .inr ⟨by omega, by simp only [DequeOp.fills]; omega⟩

/-- The calls that use deque `d`, as `Deque` has them. -/
def deque (d : Nat) : Deque G (288 * d) where
  Fill := { c // (R.op c).fills (R.own c) (R.to c) d }
  base f := (R.filling f.2).base
  front f := (R.filling f.2).front
  size f := (R.filling f.2).xs.length
  task f i := (R.filling f.2).xs.getD i 0
  sawBase f := R.ev f.1 (R.filling f.2).at0
  sawFront f := R.ev f.1 ((R.filling f.2).at0 + 1)
  slot f i := R.ev f.1 ((R.filling f.2).slot i)
  base_act f := (R.filling f.2).base_act
  front_act f := (R.filling f.2).front_act
  slot_act f i h := (R.filling f.2).slot_act i _ (by simp [List.getD, List.getElem?_eq_getElem h])
  room f i h := by have := (R.filling f.2).room; omega
  small f := (R.filling f.2).small
  done f := (R.filling f.2).won
  put f := R.ev f.1 (R.filling f.2).put
  put_act f := (R.filling f.2).put_act
  front_slot f i h := by
    have ⟨a, b, _⟩ := (R.filling f.2).in_order.2.1 i h
    exact R.po _ _ _ a b
  slot_put f i w h := R.po _ _ _ (((R.filling f.2).in_order.2.1 i h).2.2 w)
    ((R.filling f.2).in_order.2.2 w).2
  base_put f w := by
    have ⟨a, b⟩ := (R.filling f.2).in_order.2.2 w
    exact R.po _ _ _ (by omega) b
  Before f g := ∀ i j, i < (R.trace f.1).length → j < (R.trace g.1).length → G.hb (R.ev f.1 i) (R.ev g.1 j)
  one_first f g := by
    rcases R.owner _ _ d f.2 g.2 with h | h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  before_base f g b w := b _ _ ((R.filling f.2).in_order.2.2 w).2
    (by have := (R.filling g.2).in_order.1; omega)
  before_slot f g i j b hi hj := b _ _ ((R.filling f.2).in_order.2.1 i hi).2.1
    ((R.filling g.2).in_order.2.1 j hj).2.1
  only_puts e x h := by
    rcases R.words e _ h with z | ⟨c, i, l, rfl⟩
    · exact .inl z
    · rcases R.writer l (by omega) h with ⟨z, _⟩ | ⟨_, f⟩
      · cases z
      · have ⟨w, z⟩ := (R.filling f).only_put i x l h
        exact .inr ⟨⟨c, f⟩, w, by simp only [← z]⟩
  only_slots e r x u h := by
    rcases R.words e _ h with z | ⟨c, i, l, rfl⟩
    · exact .inl z
    · rcases R.writer (r := 32 + r) l (by omega) (by rw [h, Nat.add_assoc]) with ⟨z, _⟩ | ⟨_, f⟩
      · omega
      · have ⟨k, w, z⟩ := (R.filling f).only_slot i r x l u h
        exact .inr ⟨⟨c, f⟩, k, w, by simp only [← z]⟩
  Claim := { c // (R.op c).claims (R.own c) d }
  lo c := (R.claiming c.2).lo
  hi c := (R.claiming c.2).lo + (R.claiming c.2).xs.length
  got c j := (R.claiming c.2).xs.getD (j - (R.claiming c.2).lo) 0
  most c := (R.claiming c.2).most
  some_taken c := by have := (R.claiming c.2).some_taken; omega
  sawPut c := R.ev c.1 0
  look c j := R.ev c.1 ((R.claiming c.2).look (j - (R.claiming c.2).lo))
  swap c := R.ev c.1 (R.claiming c.2).swap
  saw_act c := (R.claiming c.2).saw_act
  look_act c j a b := by
    have h : j - (R.claiming c.2).lo < (R.claiming c.2).xs.length := by omega
    have := (R.claiming c.2).look_act _ _ (List.getElem?_eq_getElem h)
    rw [show (R.claiming c.2).lo + (j - (R.claiming c.2).lo) = j by omega] at this
    rw [this]; simp [List.getD, List.getElem?_eq_getElem h]
  swap_act c := (R.claiming c.2).swap_act
  saw_look c j a b := by
    have ⟨u, v⟩ := (R.claiming c.2).in_order.1 (j - (R.claiming c.2).lo) (by omega)
    exact R.po _ _ _ u (Nat.lt_trans v (R.claiming c.2).in_order.2)
  look_swap c j a b := R.po _ _ _ ((R.claiming c.2).in_order.1 (j - (R.claiming c.2).lo) (by omega)).2
    (R.claiming c.2).in_order.2
  only_swaps e x h := by
    rcases R.words e _ h with z | ⟨c, i, l, rfl⟩
    · exact .inl z
    · rcases R.writer (r := 0) l (by omega) h with ⟨_, f⟩ | ⟨z, _⟩
      · have z := (R.claiming f).only_swap i x l h
        exact .inr ⟨⟨c, f⟩, by simp only [← z]⟩
      · omega

theorem claims_of {c d j x} (h : R.Takes c d j x) : (R.op c).claims (R.own c) d := by
  unfold Takes at h
  cases o : R.op c with
  | idle => rw [o] at h; exact h.elim
  | push b g y => rw [o] at h; exact h.elim
  | take t k y => rw [o] at h; exact h.1
  | steal t k b g xs won =>
    rw [o] at h
    cases won with
    | false => exact h.elim
    | true => exact h.1

theorem fills_of {c d j x} (h : R.Puts c d j x) : (R.op c).fills (R.own c) (R.to c) d := by
  unfold Puts at h
  cases o : R.op c with
  | idle => rw [o] at h; exact h.elim
  | take t k y => rw [o] at h; exact h.elim
  | push b g y => rw [o] at h; exact h.1
  | steal t k b g xs won =>
    rw [o] at h
    cases won with
    | false => exact h.elim
    | true => exact h.1

/-- A task that was put in a deque is taken from it by one call at most, however many
threads take and steal. -/
theorem taken_once {c c' d j x y} (h : R.Takes c d j x) (h' : R.Takes c' d j y) : c = c' := by
  have ⟨a, b⟩ := ((R.claiming (R.claims_of h)).takes j x).mp h
  have ⟨a', b'⟩ := ((R.claiming (R.claims_of h')).takes j y).mp h'
  have b := (List.getElem?_eq_some_iff.mp b).1
  have b' := (List.getElem?_eq_some_iff.mp b').1
  exact R.ev_one _ _ _ _ (R.claiming (R.claims_of h)).in_order.2
    (R.claiming (R.claims_of h')).in_order.2
    ((R.deque d).taken_once (c := ⟨c, R.claims_of h⟩) (d := ⟨c', R.claims_of h'⟩) (j := j)
      ⟨a, by simp only [deque]; omega⟩ ⟨a', by simp only [deque]; omega⟩)

/-- Two calls put no task under the same number, so one that is taken is one put. -/
theorem put_once {c c' d j x y} (h : R.Puts c d j x) (h' : R.Puts c' d j y) : c = c' := by
  have ⟨w, a, b⟩ := ((R.filling (R.fills_of h)).puts j x).mp h
  have ⟨w', a', b'⟩ := ((R.filling (R.fills_of h')).puts j y).mp h'
  have b := (List.getElem?_eq_some_iff.mp b).1
  have b' := (List.getElem?_eq_some_iff.mp b').1
  exact congrArg Subtype.val ((R.deque d).put_once (f := ⟨c, R.fills_of h⟩)
    (g := ⟨c', R.fills_of h'⟩) (j := j) w w'
    ⟨a, by simp only [deque]; omega⟩ ⟨a', by simp only [deque]; omega⟩)

/-- What is taken was put, and all that the thread that put it did before happens
before all that the one that took it does after. -/
theorem taken_was_put {c d j x} (h : R.Takes c d j x) : ∃ c', R.Puts c' d j x ∧
    ∀ a b, (∀ i, i < (R.trace c').length → G.hb a (R.ev c' i)) →
      (∀ i, i < (R.trace c).length → G.hb (R.ev c i) b) → G.hb a b := by
  have ⟨a, b⟩ := ((R.claiming (R.claims_of h)).takes j x).mp h
  have l := (List.getElem?_eq_some_iff.mp b).1
  have ⟨f, w, p, q, v, s⟩ := (R.deque d).read_right (c := ⟨c, R.claims_of h⟩) (j := j) a
    (by simp only [deque]; omega)
  simp only [deque] at w p q v s
  refine ⟨f.1, ((R.filling f.2).puts j x).mpr ⟨w, p, ?_⟩, fun e g u z => ?_⟩
  · have k : j - (R.filling f.2).base < (R.filling f.2).xs.length := by omega
    simp only [List.getD, b, List.getElem?_eq_getElem k, Option.getD_some] at v
    rw [List.getElem?_eq_getElem k, ← v]
  · exact G.trans (u _ ((R.filling f.2).in_order.2.2 w).2) (G.trans s
      (z 0 (by have := (R.claiming (R.claims_of h)).in_order.2; omega)))

/-- Tasks go in the order that they were put: one that comes before a task that was
taken was taken too. -/
theorem none_skipped {c d j x k} (h : R.Takes c d j x) (l : k < j) :
    ∃ c' y, R.Takes c' d k y := by
  have ⟨a, b⟩ := ((R.claiming (R.claims_of h)).takes j x).mp h
  have b := (List.getElem?_eq_some_iff.mp b).1
  have ⟨e, p, q⟩ := (R.deque d).none_skipped _ ⟨c, R.claims_of h⟩ k rfl
    (by simp only [deque]; omega)
  simp only [deque] at p q
  have u : k - (R.claiming e.2).lo < (R.claiming e.2).xs.length := by omega
  exact ⟨e.1, _, ((R.claiming e.2).takes k _).mpr ⟨p, List.getElem?_eq_getElem u⟩⟩

/-- The owner of a deque puts two tasks in and takes one, then another worker moves
the other to its own deque. -/
def oneMoved : List (DequeOp × Nat × List Act) := [
  (.push 0 0 5, 0, [.load .acquire 16 0, .load .acquire 0 0, .store .relaxed 32 5, .store .seq_cst 16 1]),
  (.push 1 0 6, 0, [.load .acquire 16 1, .load .acquire 0 0, .store .relaxed 33 6, .store .seq_cst 16 2]),
  (.take 2 0 5, 0, [.load .acquire 16 2, .load .acquire 0 0, .load .acquire 32 5, .swap .acq_rel 0 0 1]),
  (.steal 2 1 0 0 [6] true, 0, [.load .acquire 16 2, .load .acquire 0 1, .load .acquire 304 0,
    .load .acquire 288 0, .load .acquire 33 6, .store .relaxed 320 6, .swap .acq_rel 0 1 2,
    .store .release 304 1])]

/-- `DequeRun` allows a real run: Desk.lean says why that matters. -/
theorem possible : ∃ (G : Graph) (R : DequeRun G), (∃ c, R.Takes c 0 0 5) ∧
    (∃ c, R.Takes c 0 1 6) ∧ ∃ c, R.Puts c 1 0 6 := by
  let ts := oneMoved.map (·.2.2)
  have k : Coherent ts.flatten := by decide
  have h : Laid ts := by decide
  have same : ∀ c : Fin ts.length, ∀ i : Fin ts[c].length, ts[c][i].on 0 288 = ts[c][i] := by decide
  let ev (c : Fin ts.length) (i : Nat) : (Graph.ofList ts.flatten k).E :=
    if l : i < ts[c].length then h.ev k c ⟨i, l⟩ else .inl 0
  have ev_eq (c i) (l : i < ts[c].length) : ev c i = h.ev k c ⟨i, l⟩ := dite_eq_left l
  refine ⟨Graph.ofList _ k, {
    Call := Fin ts.length
    op := fun c => (oneMoved.map (·.1))[c]
    own := fun _ => 0
    to := fun _ => 1
    trace := fun c => ts[c]
    fits := by decide
    ev := ev
    ev_act := fun c i a q => ?_
    ev_one := fun c d i j a b e => h.ev_one k c d ⟨i, a⟩ ⟨j, b⟩ (by rw [← ev_eq, ← ev_eq, e])
    po := fun c i j a b => by
      rw [ev_eq c i (Nat.lt_trans a b), ev_eq c j b]; exact h.po k c _ _ a
    words := fun e x w => ?_
    owner := fun c d _ _ _ => ?_ }, ⟨(2 : Fin 4), rfl, rfl, rfl⟩,
    ⟨(3 : Fin 4), rfl, by decide, rfl⟩, ⟨(3 : Fin 4), rfl, by decide, rfl⟩⟩
  · have ⟨l, q⟩ := List.getElem?_eq_some_iff.mp q
    rw [ev_eq c i l, h.ev_act]
    have := same c ⟨i, l⟩
    rw [← q]; exact this.symm
  · rcases h.words k e x w with z | ⟨c, i, z⟩
    · exact .inl z
    · exact .inr ⟨c, i.1, i.2, by rw [ev_eq c i.1 i.2]; exact z⟩
  · rcases Nat.lt_trichotomy c.1 d.1 with l | l | l
    · exact .inr (.inl fun i j a b => by rw [ev_eq c i a, ev_eq d j b]; exact h.calls k c d _ _ l)
    · exact .inl (Fin.ext l)
    · exact .inr (.inr fun i j a b => by rw [ev_eq d i a, ev_eq c j b]; exact h.calls k d c _ _ l)

end DequeRun
end Rc11
open Rc11

#print axioms Rc11.DequeRun.taken_once
#print axioms Rc11.DequeRun.put_once
#print axioms Rc11.DequeRun.taken_was_put
#print axioms Rc11.DequeRun.none_skipped
#print axioms Rc11.DequeRun.possible
