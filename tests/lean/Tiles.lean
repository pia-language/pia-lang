/-
That no two iterations of a parallel loop share a cell that one of them writes
(tools/pia-check/Tiles.pia, ADR 0060).

The rules find one tile for each buffer that a loop writes, and before each use
of the buffer a condition, which a goal shows, that the cell is in the tile of
this iteration. `Says` is what each form of condition says of a cell, `SaysRun`
what it says of the cells of a slice that a call is given, and `Uses` what the
rules know of one use. A slice made in the loop starts at the sum of where the
slices it was cut from start, which `lands` is.

`loop_apart` is that a cell that one iteration writes is used by no other.
`same_tile`, `same_size` and `needed` are conditions that it does not do
without: two uses with a tile each may meet, so may tiles whose size is another
one in each iteration, and so may a read of a buffer that somebody writes.
-/
namespace Pia.Tiles

/-- What iteration i owns of a buffer. -/
inductive Tile
  | cell
  | lead (base : Nat)
  | base (base : Nat)
  | run (base size : Nat)
  | owner (of : Nat → Nat)

def Owns : Tile → Nat → Nat → Prop
  | .cell, i, c => c = i
  | .lead b, i, c => c + b = i
  | .base b, i, c => c = b + i
  | .run b s, i, c => b + s * i ≤ c ∧ c < b + s * i + s
  | .owner of, i, c => of c = i

/-- The tiles of two iterations share no cell. -/
theorem apart {t : Tile} {i j c : Nat} (h : i ≠ j) (hi : Owns t i c) (hj : Owns t j c) : False := by
  cases t with
  | cell => simp only [Owns] at hi hj; omega
  | lead b => simp only [Owns] at hi hj; omega
  | base b => simp only [Owns] at hi hj; omega
  | owner of => simp only [Owns] at hi hj; omega
  | run b s =>
    simp only [Owns] at hi hj
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega

/-- `cell_in`: the condition as the code has it, with its differences. -/
def Says : Tile → Nat → Nat → Prop
  | .cell, i, c => c = i
  | .lead b, i, c => b ≤ i ∧ c = i - b
  | .base b, i, c => b ≤ c ∧ c - b = i
  | .run b s, i, c => b + s * i ≤ c ∧ c < b + s * i + s
  | .owner of, i, c => of c = i

theorem says_owns {t : Tile} {i c : Nat} (h : Says t i c) : Owns t i c := by
  cases t <;> simp only [Says, Owns] at * <;> omega

/-- `run_in`: n cells from c on are none, or one that is in the tile, or all
within a tile of several. -/
def SaysRun (t : Tile) (i c n : Nat) : Prop :=
  n = 0 ∨ (n = 1 ∧ Says t i c) ∨
    ∃ b s, t = .run b s ∧ b + s * i ≤ c ∧ c + n ≤ b + s * i + s

theorem run_owns {t : Tile} {i c n : Nat} (h : SaysRun t i c n) : ∀ d, c ≤ d → d < c + n → Owns t i d := by
  intro d h0 h1
  rcases h with h | ⟨h, hc⟩ | ⟨b, s, rfl, h2, h3⟩
  · omega
  · have : d = c := by omega
    exact this ▸ says_owns hc
  · simp only [Owns]; omega

/-- A slice made in the loop: where each one starts in the one it is cut from,
the innermost first. -/
def start (cuts : List Nat) : Nat := cuts.foldr (· + ·) 0

/-- `begins`: the sum as the code makes it, the outermost first. -/
inductive Begins : List Nat → Nat → Prop
  | whole : Begins [] 0
  | first {lo} : Begins [lo] lo
  | further {lo cuts x} : Begins cuts x → Begins (lo :: cuts) (x + lo)

theorem begins_start {cuts : List Nat} {x : Nat} (h : Begins cuts x) : x = start cuts := by
  induction h with
  | whole => rfl
  | first => simp [start]
  | further _ ih => simp only [start, List.foldr] at *; omega

/-- Cell y of the slice is this cell of the buffer. -/
def place (cuts : List Nat) (y : Nat) : Nat := start cuts + y

/-- `lands`. -/
theorem lands {cuts : List Nat} {x y : Nat} (h : Begins cuts x) : place cuts y = x + y := by
  simp only [place, begins_start h]

/-- `alone`: a use of cell c of buffer b by iteration i. The buffer is one that
no use writes, or the cell is in the one tile that the buffer has. -/
def Uses (tile : Nat → Option Tile) (i b c : Nat) (writes : Bool) : Prop :=
  match tile b with
  | none => writes = false
  | some t => Owns t i c

/-- One cell, through slices made in the loop. -/
theorem uses_cell {tile : Nat → Option Tile} {t : Tile} {i b x y : Nat} {cuts : List Nat} {w : Bool}
    (ht : tile b = some t) (hb : Begins cuts x) (h : Says t i (x + y)) : Uses tile i b (place cuts y) w := by
  simp only [Uses, ht, lands hb]
  exact says_owns h

/-- All n cells of a slice that a call is given. -/
theorem uses_run {tile : Nat → Option Tile} {t : Tile} {i b x n : Nat} {cuts : List Nat} {w : Bool}
    (ht : tile b = some t) (hb : Begins cuts x) (h : SaysRun t i x n) :
    ∀ y, y < n → Uses tile i b (place cuts y) w := by
  intro y hy
  simp only [Uses, ht, lands hb]
  exact run_owns h _ (by omega) (by omega)

/-- A cell that iteration i writes is one that no other iteration uses. The
buffers b are those from before the loop, which goals show to be apart. -/
theorem loop_apart {tile : Nat → Option Tile} {i j b c : Nat} {w : Bool} (h : i ≠ j)
    (hi : Uses tile i b c true) (hj : Uses tile j b c w) : False := by
  unfold Uses at hi hj
  split at hi
  · cases hi
  · rename_i t ht
    rw [ht] at hj
    exact apart h hi hj

/-- Both uses need the one tile. -/
theorem same_tile : ∃ t u i j c, i ≠ j ∧ Owns t i c ∧ Owns u j c :=
  ⟨.cell, .base 1, 1, 0, 1, by decide, rfl, rfl⟩

/-- The size has to be the same in each iteration (`sound`). -/
theorem same_size : ∃ s : Nat → Nat, ∃ i j c, i ≠ j ∧ Owns (.run 0 (s i)) i c ∧ Owns (.run 0 (s j)) j c :=
  ⟨fun i => if i = 1 then 4 else 2, 1, 2, 4, by decide, by simp [Owns], by simp [Owns]⟩

/-- A read without a condition needs a buffer that nobody writes. -/
theorem needed : ∃ i j c, i ≠ j ∧ Owns .cell i c ∧ ¬ Owns .cell j c :=
  ⟨0, 1, 0, by decide, rfl, by simp [Owns]⟩

end Pia.Tiles
