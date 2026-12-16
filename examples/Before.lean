-- The assumption is any natural n (including zero).
theorem keepAddZero (n : Nat) (_h : n ≥ 0) : n + 0 = n := by
  rfl

theorem proofEdit (n : Nat) : n + 0 = n := by
  rfl
