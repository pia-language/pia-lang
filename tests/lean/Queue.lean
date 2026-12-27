/-
The run queue of Pia.Task (#81): the rules under lib/Pia/Task/Queue.pia, for one
task among any number of others.

A task is in the queue, in lines of waiting tasks, or in neither, and its cell
says what it is doing. The queue and the lines are linked lists of cells, so
three things must hold of every task: a list names it only while its cell is
there; it is in the queue at most once, since a cell has one link; and it is
always somewhere that it can go on from.

Each function of the module is a step here, on the task that it is about. The
other tasks take steps between any two of its own, in any order: they call it
from a line, wake it, or end while it waits for them. Tasks of one thread change
only where they wait, so no step is seen half done.

`queued` and `stands` are the truth: how often the queue and the lines name the
task. The code cannot see them. It has `st` and `lines`, the word in the cell.
What the module answers by stopping the program is no step.
-/

inductive St
  | ready | asleep | woken | ended | lining | lined
  deriving DecidableEq

structure Cell where
  live : Bool      -- the cell is the task's
  runs : Bool
  rests : Bool     -- it said that it waits when it stops next
  parked : Bool    -- it waits for a task that it joins
  queued : Nat     -- how often the queue names it
  stands : Nat     -- how many lines name it
  lines : Nat      -- what its cell says of that
  st : St

/-- `install` puts a new task in the queue. -/
def Cell.fresh : Cell := ⟨true, false, false, false, 1, 0, 0, .ready⟩

open St in
inductive Step : Cell → Cell → Prop
  -- `turn` takes it out of the queue.
  | go (t : Cell) : 0 < t.queued →
      Step t { t with queued := t.queued - 1, runs := true }
  | stand (t : Cell) : t.runs = true → t.lines = 0 →
      Step t { t with stands := t.stands + 1, lines := t.lines + 1, st := lining,
                      rests := true }
  | stand_alone (t : Cell) : t.runs = true →
      Step t { t with stands := t.stands + 1, lines := t.lines + 1, st := lining,
                      rests := true }
  -- `quit`, in another line still, or called already, and otherwise.
  | quit (t : Cell) : t.runs = true → 0 < t.stands →
      (t.lines - 1 ≠ 0 ∨ t.st ≠ lining) →
      Step t { t with stands := t.stands - 1, lines := t.lines - 1 }
  | quit_last (t : Cell) : t.runs = true → 0 < t.stands → t.lines - 1 = 0 →
      t.st = lining →
      Step t { t with stands := t.stands - 1, lines := t.lines - 1, st := ready,
                      rests := false }
  -- `call` and `dismiss`, by the task itself or another.
  | call_out (t : Cell) : 0 < t.stands → (t.st = lined ∨ t.st = asleep) →
      Step t { t with stands := t.stands - 1, lines := t.lines - 1, st := ready,
                      queued := t.queued + 1 }
  | call_in (t : Cell) : 0 < t.stands → t.st ≠ lined → t.st ≠ asleep →
      Step t { t with stands := t.stands - 1, lines := t.lines - 1, st := woken }
  | sleep (t : Cell) : t.runs = true → Step t { t with rests := true }
  -- `wake`, of a task whose cell is there. In any other state it does nothing.
  | wake_out (t : Cell) : t.live = true → t.st = asleep →
      Step t { t with st := ready, queued := t.queued + 1 }
  | wake_in (t : Cell) : t.live = true → t.st = ready →
      Step t { t with st := woken }
  -- What `turn` does when the task stops: it has ended, or given its memory
  -- back, or joins another, or waits in a line, or sleeps, or only paused.
  | ends (t : Cell) : t.runs = true → t.lines = 0 →
      Step t { t with runs := false, rests := false, st := ended }
  | vanishes (t : Cell) : t.runs = true → t.lines = 0 →
      Step t { t with runs := false, rests := false, st := ended, live := false }
  | parks (t : Cell) : t.runs = true →
      Step t { t with runs := false, rests := false, parked := true }
  | lines_up (t : Cell) : t.runs = true → t.rests = true → t.st = lining →
      Step t { t with runs := false, rests := false, st := lined }
  | dozes (t : Cell) : t.runs = true → t.rests = true → t.st ≠ lining →
      t.st ≠ woken →
      Step t { t with runs := false, rests := false, st := asleep }
  | uses_wake (t : Cell) : t.runs = true → t.rests = true → t.st = woken →
      Step t { t with runs := false, rests := false, st := ready,
                      queued := t.queued + 1 }
  | pauses (t : Cell) : t.runs = true → t.rests = false →
      Step t { t with runs := false, queued := t.queued + 1 }
  -- The task that it joins has ended.
  | unparks (t : Cell) : t.parked = true →
      Step t { t with parked := false, queued := t.queued + 1 }
  -- Whoever joined it gives its cell back.
  | joined (t : Cell) : t.st = ended → Step t { t with live := false }

inductive Reached : Cell → Prop
  | start : Reached Cell.fresh
  | step {t u : Cell} : Reached t → Step t u → Reached u

open St in
/-- Where a task is, of which there is one answer. -/
def Kept (t : Cell) : Prop :=
  t.lines = t.stands ∧
  (t.live = false → t.st = ended) ∧
  (t.st = lining → 0 < t.stands) ∧
  ((t.st = ended ∧ t.runs = false ∧ t.parked = false ∧ t.queued = 0 ∧ t.stands = 0) ∨
   (t.runs = true ∧ t.parked = false ∧ t.queued = 0 ∧
      (t.st = ready ∨ t.st = woken ∨ t.st = lining)) ∨
   (t.runs = false ∧ t.parked = false ∧ t.queued = 1 ∧
      (t.st = ready ∨ t.st = woken ∨ t.st = lining) ∧ t.rests = false) ∨
   (t.runs = false ∧ t.parked = true ∧ t.queued = 0 ∧
      (t.st = ready ∨ t.st = woken ∨ t.st = lining) ∧ t.rests = false) ∨
   (t.runs = false ∧ t.parked = false ∧ t.queued = 0 ∧ t.st = lined ∧
      0 < t.stands ∧ t.rests = false) ∨
   (t.runs = false ∧ t.parked = false ∧ t.queued = 0 ∧ t.st = asleep ∧
      t.rests = false))

theorem kept {t : Cell} (h : Reached t) : Kept t := by
  induction h with
  | start => simp [Kept, Cell.fresh]
  | @step t u _ s ih =>
    rcases t with ⟨live, runs, rests, parked, queued, stands, lines, st⟩
    cases s <;> cases st <;> cases live <;> cases runs <;> cases rests <;>
      cases parked <;> simp_all [Kept] <;> omega

/-- No list names a task whose cell has gone, so nothing reads or writes there. -/
theorem no_stale {t : Cell} (h : Reached t) (gone : t.live = false) :
    t.queued = 0 ∧ t.stands = 0 ∧ t.runs = false ∧ t.parked = false := by
  obtain ⟨_, hl, _, hk⟩ := kept h
  have := hl gone
  simp_all

/-- A task is in the queue once at most, and not while it runs, so its one link
is free when it is put there. -/
theorem once {t : Cell} (h : Reached t) :
    t.queued ≤ 1 ∧ (t.runs = true → t.queued = 0) := by
  obtain ⟨_, _, _, hk⟩ := kept h
  rcases hk with h | h | h | h | h | h <;> simp_all

/-- A task that has not ended is somewhere that it goes on from: it runs, it is
in the queue, the task it joins has yet to end, a line will call it, or it
sleeps, and `wake` finds it so. -/
theorem none_lost {t : Cell} (h : Reached t) (there : t.st ≠ .ended) :
    t.runs = true ∨ t.queued = 1 ∨ t.parked = true ∨
    (t.st = .lined ∧ 0 < t.stands) ∨ t.st = .asleep := by
  obtain ⟨_, _, _, hk⟩ := kept h
  rcases hk with h | h | h | h | h | h <;> simp_all

/-- A task that waits in a line goes on when it is called. -/
theorem called_goes_on {t u : Cell} (h : Reached t) (waits : t.st = .lined)
    (s : Step t u) (called : u.stands < t.stands) : u.queued = 1 := by
  obtain ⟨_, _, _, hk⟩ := kept h
  cases s <;> simp_all

/-- A wake that comes before the sleep is not lost: a task that was woken goes
back in the queue when it stops, though it said that it would sleep. -/
theorem early_wake {t u : Cell} (h : Reached t) (woken : t.st = .woken)
    (s : Step t u) : u.st ≠ .asleep := by
  obtain ⟨_, _, _, hk⟩ := kept h
  cases s <;> simp_all
