import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_141

theorem roots7 (f : ℝ → ℝ) (hc : Continuous f) (s0 : 0 < f (1/2 : ℝ)) (s1 : f (153/200 : ℝ) < 0) (s2 : 0 < f (71/80 : ℝ)) (s3 : f (47/50 : ℝ) < 0) (s4 : 0 < f (403/400 : ℝ)) (s5 : f (91/80 : ℝ) < 0) (s6 : 0 < f (231/200 : ℝ)) (s7 : f (29/25 : ℝ) < 0) :
    ∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ f x = 0 := by
  obtain ⟨x0, hx0, hr0⟩ := intermediate_value_Ioo' (a := (1/2 : ℝ)) (b := (153/200 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s1, s0⟩)
  obtain ⟨hl0, hu0⟩ := hx0
  obtain ⟨x1, hx1, hr1⟩ := intermediate_value_Ioo (a := (153/200 : ℝ)) (b := (71/80 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s1, s2⟩)
  obtain ⟨hl1, hu1⟩ := hx1
  obtain ⟨x2, hx2, hr2⟩ := intermediate_value_Ioo' (a := (71/80 : ℝ)) (b := (47/50 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s3, s2⟩)
  obtain ⟨hl2, hu2⟩ := hx2
  obtain ⟨x3, hx3, hr3⟩ := intermediate_value_Ioo (a := (47/50 : ℝ)) (b := (403/400 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s3, s4⟩)
  obtain ⟨hl3, hu3⟩ := hx3
  obtain ⟨x4, hx4, hr4⟩ := intermediate_value_Ioo' (a := (403/400 : ℝ)) (b := (91/80 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s5, s4⟩)
  obtain ⟨hl4, hu4⟩ := hx4
  obtain ⟨x5, hx5, hr5⟩ := intermediate_value_Ioo (a := (91/80 : ℝ)) (b := (231/200 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s5, s6⟩)
  obtain ⟨hl5, hu5⟩ := hx5
  obtain ⟨x6, hx6, hr6⟩ := intermediate_value_Ioo' (a := (231/200 : ℝ)) (b := (29/25 : ℝ)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨s7, s6⟩)
  obtain ⟨hl6, hu6⟩ := hx6
  have h01 : x0 ≠ x1 := ne_of_lt (by linarith)
  have h02 : x0 ≠ x2 := ne_of_lt (by linarith)
  have h03 : x0 ≠ x3 := ne_of_lt (by linarith)
  have h04 : x0 ≠ x4 := ne_of_lt (by linarith)
  have h05 : x0 ≠ x5 := ne_of_lt (by linarith)
  have h06 : x0 ≠ x6 := ne_of_lt (by linarith)
  have h12 : x1 ≠ x2 := ne_of_lt (by linarith)
  have h13 : x1 ≠ x3 := ne_of_lt (by linarith)
  have h14 : x1 ≠ x4 := ne_of_lt (by linarith)
  have h15 : x1 ≠ x5 := ne_of_lt (by linarith)
  have h16 : x1 ≠ x6 := ne_of_lt (by linarith)
  have h23 : x2 ≠ x3 := ne_of_lt (by linarith)
  have h24 : x2 ≠ x4 := ne_of_lt (by linarith)
  have h25 : x2 ≠ x5 := ne_of_lt (by linarith)
  have h26 : x2 ≠ x6 := ne_of_lt (by linarith)
  have h34 : x3 ≠ x4 := ne_of_lt (by linarith)
  have h35 : x3 ≠ x5 := ne_of_lt (by linarith)
  have h36 : x3 ≠ x6 := ne_of_lt (by linarith)
  have h45 : x4 ≠ x5 := ne_of_lt (by linarith)
  have h46 : x4 ≠ x6 := ne_of_lt (by linarith)
  have h56 : x5 ≠ x6 := ne_of_lt (by linarith)
  refine ⟨({x0, x1, x2, x3, x4, x5, x6} : Finset ℝ), ?_, ?_⟩
  · have hcard : (({x0, x1, x2, x3, x4, x5, x6} : Finset ℝ)).card = 7 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56]
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith, hr0⟩
    · exact ⟨by linarith, hr1⟩
    · exact ⟨by linarith, hr2⟩
    · exact ⟨by linarith, hr3⟩
    · exact ⟨by linarith, hr4⟩
    · exact ⟨by linarith, hr5⟩
    · exact ⟨by linarith, hr6⟩

end PEqualNP.Outside.L_gct_141

theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  refine PEqualNP.Outside.L_gct_141.roots7 _ (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
