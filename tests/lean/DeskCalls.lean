
/-! What the compiled calls do. This follows Desk.lean, and a `calls` that piac
wrote: for each call, the function, the numbers that it was given (the first
is the number of the desk's block on the heap), those that it returned, and its
steps. -/

def opOf : String × List Nat × List Nat × List Act → Option Op
  | ("Pia.Sync.Handover.draw", [_], [n], _) => some (.draw n)
  | ("Pia.Sync.Handover.called", [_, _], _, _) => some .look
  | ("Pia.Sync.Handover.stay", [_, _], _, _) => some .look
  | ("Pia.Sync.Handover.take_turn", [_, n], _, _) => some (.take n)
  | ("Pia.Sync.Handover.end_turn", [_, n], _, _) => some (.put n)
  | _ => none

/-- Each call takes the steps that `Run` asks for. -/
theorem code_fits : (calls.all fun c =>
    match opOf c with
    | some o => decide (o.fits c.2.2.2)
    | none => false) = true := by decide

/-- And there are some of each function. -/
theorem each_called :
    (["Pia.Sync.Handover.draw", "Pia.Sync.Handover.called", "Pia.Sync.Handover.stay",
      "Pia.Sync.Handover.take_turn", "Pia.Sync.Handover.end_turn"].all fun f =>
      calls.any fun c => c.1 == f) = true := by decide

#print axioms code_fits
