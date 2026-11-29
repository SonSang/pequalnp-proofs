import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68110 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37609081252 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [23, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 27] }], output := 29 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
