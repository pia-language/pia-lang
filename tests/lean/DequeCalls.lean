/-! What the compiled calls do. This follows Desk.lean, Deque.lean and a `calls` that
piac wrote from tests/orders/deque.pia: for each call, the function, the length of
each deque with the other numbers that it was given, what it returned, and its
steps. -/

/-- The tasks that the steps of a `steal` read, each before it is written. -/
def tasksOf : List Act → List Nat
  | .load _ _ x :: .store .relaxed _ _ :: l => x :: tasksOf l
  | _ => []

/-- What a call says that it did. One that returned 0 took and put nothing. -/
def opOf : String × List Nat × List Nat × List Act → Option DequeOp
  | ("Pia.Task.Deque.push", [288, x], [1], .load _ _ b :: .load _ _ g :: _) => some (.push b g x)
  | ("Pia.Task.Deque.push", [288, _], [0], _) => some .idle
  | ("Pia.Task.Deque.take", [288], [0], _) => some .idle
  | ("Pia.Task.Deque.take", [288], [x], .load _ _ t :: l) =>
    match l.getLast? with
    | some (.swap _ _ h _) => some (.take t h x)
    | _ => none
  | ("Pia.Task.Deque.steal", [288, 288], [n],
      .load _ _ t :: .load _ _ h :: .load _ _ b :: .load _ _ g :: l) =>
    let xs := tasksOf l
    if n = 0 then some (if xs = [] then .idle else .steal t h b g xs false)
    else if n = xs.length then some (.steal t h b g xs true) else none
  | _ => none

/-- Whether a call takes the steps that `DequeRun` asks for. -/
def right (c : String × List Nat × List Nat × List Act) : Bool :=
  match opOf c with
  | some o => decide (o.fits c.2.2.2)
  | none => false

theorem code_fits : calls.all right = true := by decide

/-- And there are some of each function, that found a task and that did not. -/
theorem each_called : ([("Pia.Task.Deque.push", true), ("Pia.Task.Deque.take", true),
    ("Pia.Task.Deque.take", false)].all fun (f, found) =>
      calls.any fun c => c.1 == f && (c.2.2.1 != [0]) == found) = true := by decide

#print axioms code_fits

/-! StealCalls.lean goes on with those of tests/orders/deque_steal.pia. -/
namespace Steal
