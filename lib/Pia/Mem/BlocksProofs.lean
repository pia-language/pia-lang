import Statements

/-! The model of Pia.Mem.Blocks (ADR 0100): a heap is the set of live
blocks, `Int → Bool`, so there is no bound on how many blocks a heap
has. `take` adds a block, `give` removes it, and each axiom holds by
cases on whether the block asked about is the one changed. -/

namespace BlocksProofs

theorem sets : Pia.Mem.Blocks.sets :=
  ⟨{ heap := Int → Bool,
     none := fun _ => false,
     live := fun h b => h b,
     take := fun h b => fun c => decide (c = b) || h c,
     give := fun h b => fun c => decide (c ≠ b) && h c,
     none_live := fun _ _ => rfl,
     take_live := fun _ _ _ _ => rfl,
     give_live := fun _ _ _ _ => rfl },
   rfl, HEq.rfl, HEq.rfl⟩

end BlocksProofs
