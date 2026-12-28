/-! What the calls of tests/orders/deque_steal.pia do, `Steal.calls`. This follows
DequeCalls.lean. -/

theorem code_fits : calls.all right = true := by decide

/-- A `steal` that moved tasks, two of them once, one that another worker was quicker
than, and one that found none. -/
theorem each_called : ([DequeOp.steal 3 0 0 0 [1, 2] true, .steal 3 0 0 0 [1, 2] false, .idle].all
    fun o => calls.any fun c => c.1 == "Pia.Task.Deque.steal" && opOf c == some o) = true := by
  decide

#print axioms code_fits

end Steal
