/-! What the compiled calls do. This follows Desk.lean and Slot.lean, and a `calls`
that piac wrote from tests/orders/slot.pia. -/

def opOf : String × List Nat × List Nat × List Act → Option SlotOp
  | ("Pia.Sync.Handover.take", _, _, _) => some .take
  | ("Pia.Sync.Handover.put", _, _, _) => some .put
  | _ => none

/-- Each call takes the steps that `SlotRun` asks for. -/
theorem code_fits : (calls.all fun c =>
    match opOf c with
    | some o => decide (o.fits c.2.2.2)
    | none => false) = true := by decide

/-- And there are some of each function. -/
theorem each_called :
    (["Pia.Sync.Handover.take", "Pia.Sync.Handover.put"].all fun f =>
      calls.any fun c => c.1 == f) = true := by decide

#print axioms code_fits
