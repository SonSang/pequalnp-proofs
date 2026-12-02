import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_166

theorem ispan {d : ℕ} (X Y : Set (MvPolynomial (Fin d) ℂ))
    (h : Submodule.span ℂ X = Submodule.span ℂ Y) : Ideal.span X ≤ Ideal.span Y := by
  refine Ideal.span_le.mpr fun x hx => ?_
  have h1 : x ∈ Submodule.span ℂ Y := h ▸ Submodule.subset_span hx
  have h2 : Submodule.span ℂ Y ≤ (Ideal.span Y).restrictScalars ℂ :=
    Submodule.span_le.mpr Ideal.subset_span
  exact h2 h1

end PEqualNP.Outside.L_gct_166

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hc hsum
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range fun j => g j - 1)
  have hfin : b.Finite := (Set.finite_range _).subset hbs
  have hs : (hfin.toFinset : Set (MvPolynomial (Fin d) ℂ)) = b := hfin.coe_toFinset
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [hs]
    exact le_antisymm (PEqualNP.Outside.L_gct_166.ispan _ _ hspan)
      (PEqualNP.Outside.L_gct_166.ispan _ _ hspan.symm)
  · have hli' : LinearIndependent ℂ
        (fun x : ((hfin.toFinset : Set (MvPolynomial (Fin d) ℂ)) : Type) => (x : MvPolynomial (Fin d) ℂ)) := by
      rw [hs]; exact hli
    have hcard := finrank_span_finset_eq_card hli'
    rw [hs, hspan] at hcard
    rw [← hcard]
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCq : MvPolynomial.C (q : ℂ) ∈ Submodule.span ℂ (Set.range g) :=
      hsum ▸ Submodule.sum_mem _ (fun j _ => Submodule.subset_span ⟨j, rfl⟩)
    have h1eq : (1 : MvPolynomial (Fin d) ℂ) = (q : ℂ)⁻¹ • MvPolynomial.C (q : ℂ) := by
      rw [MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one]
    have h1W : (1 : MvPolynomial (Fin d) ℂ) ∈ Submodule.span ℂ (Set.range g) := by
      rw [h1eq]; exact Submodule.smul_mem _ _ hCq
    have hle : Submodule.span ℂ (Set.range fun j => g j - 1) ≤ Submodule.span ℂ (Set.range g) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) h1W
    have hz : ∀ x ∈ Submodule.span ℂ (Set.range fun j => g j - 1),
        MvPolynomial.constantCoeff x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; simp [hc j]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [MvPolynomial.smul_eq_C_mul, hx]
    have h1U : (1 : MvPolynomial (Fin d) ℂ) ∉ Submodule.span ℂ (Set.range fun j => g j - 1) := by
      intro h
      have := hz 1 h
      simp at this
    have hlt : Submodule.span ℂ (Set.range fun j => g j - 1) < Submodule.span ℂ (Set.range g) :=
      lt_of_le_of_ne hle (fun h => h1U (h ▸ h1W))
    exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)
