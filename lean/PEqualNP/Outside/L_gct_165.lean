import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  have hp : (∑ j : Fin q, (MvPolynomial.X none + ∑ k, MvPolynomial.C (l k (0, j)) * MvPolynomial.X (some k)) * (MvPolynomial.X none + ∑ k, MvPolynomial.C (l k (1, j)) * MvPolynomial.X (some k)) * (MvPolynomial.X none + ∑ k, MvPolynomial.C (l k (2, j)) * MvPolynomial.X (some k)) : MvPolynomial (Option (Fin d)) ℂ)
      = MvPolynomial.C (q : ℂ) * MvPolynomial.X none ^ 3 := by
    apply MvPolynomial.funext
    intro x
    have h1 := h (x none) (fun k => x (some k))
    have e : ∀ (c : Fin 3) (j : Fin q), ∑ k, l k (c, j) * x (some k) = ∑ k, x (some k) * l k (c, j) :=
      fun c j => Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp only [map_sum, map_mul, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, e]
    exact h1
  have h2 := congrArg (MvPolynomial.aeval (fun o : Option (Fin d) => o.elim ε u)) hp
  simpa using h2
