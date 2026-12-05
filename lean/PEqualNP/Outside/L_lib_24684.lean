import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24684 : (∀ (n r : ℕ) (f : ℕ → ℕ), (∀ a : ℕ, f a < n) →
  let t : ℕ := ((List.range r).map (fun i => f (i + 1) * n ^ i)).sum;
  t < n ^ r ∧ ∀ a : ℕ, 1 ≤ a → a ≤ r → PEqualNP.UniformTemplate.dig n t a = f a) := by
  intro n r f hf
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0)
  have key : ∀ r : ℕ, ((List.range r).map (fun i => f (i + 1) * n ^ i)).sum < n ^ r ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ r →
        PEqualNP.UniformTemplate.dig n (((List.range r).map (fun i => f (i + 1) * n ^ i)).sum) a = f a := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp, ?_⟩
      intro a h1 h2; omega
    | succ r ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      generalize ((List.range r).map (fun i => f (i + 1) * n ^ i)).sum = t at h1 h2 ⊢
      have hp : 0 < n ^ r := Nat.pow_pos hn
      constructor
      · have hfr : f (r + 1) + 1 ≤ n := hf (r + 1)
        calc t + f (r + 1) * n ^ r < n ^ r + f (r + 1) * n ^ r := by omega
          _ = (f (r + 1) + 1) * n ^ r := by ring
          _ ≤ n * n ^ r := Nat.mul_le_mul_right _ hfr
          _ = n ^ (r + 1) := by ring
      · intro a ha har
        unfold PEqualNP.UniformTemplate.dig
        rcases Nat.lt_or_ge r a with hlt | hge
        · have hae : a = r + 1 := by omega
          subst hae
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]
          exact Nat.mod_eq_of_lt (hf _)
        · have h3 := h2 a ha hge
          unfold PEqualNP.UniformTemplate.dig at h3
          have hsplit : n ^ r = n ^ (a - 1) * (n * n ^ (r - a)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hq : 0 < n ^ (a - 1) := Nat.pow_pos hn
          have e : t + f (r + 1) * n ^ r = t + n ^ (a - 1) * (n * (f (r + 1) * n ^ (r - a))) := by
            rw [hsplit]; ring
          rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left]
          exact h3
  exact key r
