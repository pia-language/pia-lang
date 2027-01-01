/-! What the compiled calls do. This follows Desk.lean and Board.lean, and a `calls`
that piac wrote from tests/orders/board_line.pia: for each call, the function, the
numbers that it was given (the first is the number of the board's block on the
heap), those that it returned, and its steps. -/

def opOf : String × List Nat × List Nat × List Act → Option BoardOp
  | ("Pia.Sync.Handover.draw", [_], [n], _) => some (.draw n)
  | ("Pia.Sync.Handover.may_read", [_, _], _, _) => some .look
  | ("Pia.Sync.Handover.may_write", [_, _], _, _) => some .look
  | ("Pia.Sync.Handover.stay_to_read", [_, _], _, _) => some .look
  | ("Pia.Sync.Handover.stay_to_write", [_, _], _, _) => some .look
  | ("Pia.Sync.Handover.look", [_], _, _) => some .look
  | ("Pia.Sync.Handover.start_read", [_, n], _, _) => some (.startRead n)
  | ("Pia.Sync.Handover.end_read", [_], _, _) => some .endRead
  | ("Pia.Sync.Handover.start_write", [_, n], _, _) => some (.startWrite n)
  | ("Pia.Sync.Handover.end_write", [_, n], _, _) => some (.endWrite n)
  | _ => none

/-- Each call takes the steps that `BoardRun` asks for. -/
theorem code_fits : (calls.all fun c =>
    match opOf c with
    | some o => decide (o.fits c.2.2.2)
    | none => false) = true := by decide

/-- And there are some of each function. -/
theorem each_called :
    (["Pia.Sync.Handover.draw", "Pia.Sync.Handover.may_read", "Pia.Sync.Handover.may_write",
      "Pia.Sync.Handover.stay_to_read", "Pia.Sync.Handover.stay_to_write",
      "Pia.Sync.Handover.look", "Pia.Sync.Handover.start_read", "Pia.Sync.Handover.end_read",
      "Pia.Sync.Handover.start_write", "Pia.Sync.Handover.end_write"].all fun f =>
      calls.any fun c => c.1 == f) = true := by decide

#print axioms code_fits
