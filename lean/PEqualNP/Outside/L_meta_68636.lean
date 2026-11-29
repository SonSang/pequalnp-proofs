import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68636 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [23, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 26] }], output := 27 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
