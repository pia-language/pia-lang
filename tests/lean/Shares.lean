/-
What the cells of a buffer hold that the iterations of a parallel loop write
(tools/pia-check/Shares.pia, ADR 0060, ADR 0122).

Memory is a number for each cell. The iterations run in any order, a piece of
each at a time, so what they did so far is a list of writes, each by one of
them and in its own tile: that is what Tiles.lean and the goals of the loop
show. `own_kept` is that the writes of the others leave the cells of iteration
i as they were, so what i finds there is what it left, or what was there before
the loop when it has written nothing yet. `rest_left` is that the cells that no
iteration owns are after the loop as they were before it.

`agreed` (tools/pia-check/Agreed.pia) is about what the loop's own `ensures`
says. It is asked at the end of an iteration, once what the others did is
forgotten, so it holds of every memory that has in the cells of iteration i what
i left there. After the last write of i the memory is one of those, and so it is
after the loop: what is written in between is by the others. `needs_last` is why
the assert has to come after the iteration's last write.

`in_some` says of each kind of tile that a cell of one is in the range that the
fact after the loop is about, so that a cell outside the range is in none.
`needs_range` is why that range has to be all of the loop's.
-/
namespace Pia.Shares

/-- What iteration i owns: cell r is number i, or r less the base is, or r and
what is added to it is, or it is one of the k cells from k * i on. -/
inductive Tile where
  | cell
  | base (b : Int)
  | lead (d : Int)
  | size (k : Int)

def Tile.has : Tile → Int → Int → Prop
  | .cell, i, r => r = i
  | .base b, i, r => r + -b = i
  | .lead d, i, r => r + d = i
  | .size k, i, r => k * i ≤ r ∧ r < k * i + k

/-- The condition of the fact after the loop, for iterations from lo up to hi. -/
def Tile.some : Tile → Int → Int → Int → Prop
  | .cell, lo, hi, r => lo ≤ r ∧ r < hi
  | .base b, lo, hi, r => lo ≤ r + -b ∧ r + -b < hi
  | .lead d, lo, hi, r => lo ≤ r + d ∧ r + d < hi
  | .size k, lo, hi, r => k * lo ≤ r ∧ r < k * hi

theorem size_pos {k i r : Int} (h : k * i ≤ r ∧ r < k * i + k) : 0 < k := by omega

/-- No cell is in the tiles of two iterations. -/
theorem apart {t : Tile} {i j r : Int} (hi : t.has i r) (hj : t.has j r) : i = j := by
  cases t with
  | cell => simp only [Tile.has] at *; omega
  | base b => simp only [Tile.has] at *; omega
  | lead d => simp only [Tile.has] at *; omega
  | size k =>
    simp only [Tile.has] at *
    have hk := size_pos hi
    have step : ∀ a b : Int, a < b → k * a + k ≤ k * b := by
      intro a b hab
      have := Int.mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) (Int.le_of_lt hk)
      rwa [Int.mul_add, Int.mul_one] at this
    rcases Int.lt_trichotomy i j with h | h | h
    · have := step i j h; omega
    · exact h
    · have := step j i h; omega

/-- A cell of the tile of an iteration is in the range. -/
theorem in_some {t : Tile} {lo hi i r : Int} (h0 : lo ≤ i) (h1 : i < hi) (h : t.has i r) :
    t.some lo hi r := by
  cases t with
  | cell => simp only [Tile.has, Tile.some] at *; omega
  | base b => simp only [Tile.has, Tile.some] at *; omega
  | lead d => simp only [Tile.has, Tile.some] at *; omega
  | size k =>
    simp only [Tile.has, Tile.some] at *
    have hk := Int.le_of_lt (size_pos h)
    have a := Int.mul_le_mul_of_nonneg_left h0 hk
    have b := Int.mul_le_mul_of_nonneg_left (show i + 1 ≤ hi by omega) hk
    rw [Int.mul_add, Int.mul_one] at b
    omega

abbrev Memory := Int → Int

/-- A write: which iteration's, to which cell, and what. -/
structure Write where
  by' : Int
  cell : Int
  value : Int

def write (m : Memory) (w : Write) : Memory := fun r => if r = w.cell then w.value else m r

/-- Memory after some writes. -/
def after (m : Memory) (ws : List Write) : Memory := ws.foldl write m

theorem after_same {ws : List Write} {r : Int} (h : ∀ w ∈ ws, w.cell ≠ r) (m : Memory) :
    after m ws r = m r := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    have hw : r ≠ w.cell := fun e => h w (by simp) e.symm
    have hi := ih (fun v hv => h v (by simp [hv])) (write m w)
    simp only [after, List.foldl_cons] at *
    rw [hi]
    simp [write, hw]

theorem own_kept {t : Tile} {i : Int} {m : Memory} {ws : List Write}
    (ho : ∀ w ∈ ws, w.by' ≠ i) (hw : ∀ w ∈ ws, t.has w.by' w.cell) (r : Int) (hr : t.has i r) :
    after m ws r = m r :=
  after_same (fun w h e => ho w h (apart (hw w h) (e ▸ hr))) m

theorem rest_left {t : Tile} {lo hi : Int} {m : Memory} {ws : List Write}
    (hb : ∀ w ∈ ws, lo ≤ w.by' ∧ w.by' < hi) (hw : ∀ w ∈ ws, t.has w.by' w.cell)
    (r : Int) (hr : ¬ t.some lo hi r) : after m ws r = m r :=
  after_same (fun w h e => by
    subst e
    exact hr (in_some (hb w h).1 (hb w h).2 (hw w h))) m

/-- What iteration i showed of every memory that agrees with its own on its
cells holds after the loop: ws is what was written up to the assert, and vs what
was from there on, none of it by i. -/
theorem agreed {t : Tile} {i : Int} {m : Memory} {ws vs : List Write} {P : Memory → Prop}
    (hp : ∀ m' : Memory, (∀ r, t.has i r → m' r = after m ws r) → P m')
    (ho : ∀ w ∈ vs, w.by' ≠ i) (hw : ∀ w ∈ vs, t.has w.by' w.cell) :
    P (after m (ws ++ vs)) := by
  refine hp _ (fun r hr => ?_)
  have h : after m (ws ++ vs) = after (after m ws) vs := by simp [after, List.foldl_append]
  rw [h]
  exact own_kept ho hw r hr

/-- So when each iteration of the loop showed it at some point after its last
write, it holds of all of them. -/
theorem agreed_all {t : Tile} {lo hi : Int} {m : Memory} {us : List Write}
    {P : Int → Memory → Prop} (hw : ∀ w ∈ us, t.has w.by' w.cell)
    (hp : ∀ i, lo ≤ i → i < hi → ∃ ws vs, us = ws ++ vs ∧ (∀ w ∈ vs, w.by' ≠ i) ∧
      ∀ m' : Memory, (∀ r, t.has i r → m' r = after m ws r) → P i m') :
    ∀ i, lo ≤ i ∧ i < hi → P i (after m us) := by
  intro i h
  obtain ⟨ws, vs, e, ho, hm⟩ := hp i h.1 h.2
  subst e
  exact agreed hm ho (fun w h => hw w (List.mem_append_right ws h))

/-- With a write of the iteration's own after the assert, the fact is wrong. -/
theorem needs_last : ∃ (m : Memory) (ws vs : List Write) (P : Memory → Prop),
    (∀ m' : Memory, (∀ r, Tile.cell.has 0 r → m' r = after m ws r) → P m') ∧
    (∀ w ∈ vs, Tile.cell.has w.by' w.cell) ∧ ¬ P (after m (ws ++ vs)) :=
  ⟨fun _ => 0, [⟨0, 0, 1⟩], [⟨0, 0, 2⟩], fun m => m 0 = 1,
    fun m' h => by show m' 0 = 1; rw [h 0 rfl]; simp [after, write], by simp [Tile.has],
    by simp [after, write]⟩

/-- With a range that leaves the last iteration out, the fact is wrong. -/
theorem needs_range : ∃ (m : Memory) (ws : List Write),
    (∀ w ∈ ws, 0 ≤ w.by' ∧ w.by' < 2) ∧ (∀ w ∈ ws, Tile.cell.has w.by' w.cell) ∧
    ¬ Tile.cell.some 0 1 1 ∧ after m ws 1 ≠ m 1 :=
  ⟨fun _ => 0, [⟨1, 1, 5⟩], by simp, by simp [Tile.has], by simp [Tile.some],
    by simp [after, write]⟩

/-- And so is the one inside the loop when it is about another's cell. -/
theorem needs_own : ∃ (m : Memory) (ws : List Write),
    (∀ w ∈ ws, w.by' ≠ 0) ∧ (∀ w ∈ ws, Tile.cell.has w.by' w.cell) ∧ after m ws 1 ≠ m 1 :=
  ⟨fun _ => 0, [⟨1, 1, 5⟩], by simp, by simp [Tile.has], by simp [after, write]⟩

end Pia.Shares
