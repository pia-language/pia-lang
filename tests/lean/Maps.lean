import Statements

namespace Maps

/-- An association list, newest first: a key is held when some entry's key
is the same as it. -/
theorem lists : maps.lists := by
  intro k same v _ _ _ _ _
  exact ⟨{ map := List (k × v),
           empty := [],
           has := fun m z => m.any (fun p => same p.1 z),
           put := fun m x y => (x, y) :: m,
           empty_has := fun _ => rfl,
           put_has := fun _ _ _ _ => rfl }⟩

end Maps
