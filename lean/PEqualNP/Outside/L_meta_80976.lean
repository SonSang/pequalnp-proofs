import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80976 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11897660476 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 27] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [28, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [30, 29] }], output := 31 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
