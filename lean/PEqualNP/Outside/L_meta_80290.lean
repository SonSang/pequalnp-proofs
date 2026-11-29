import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80290 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58297551372 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 25] }], output := 26 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
