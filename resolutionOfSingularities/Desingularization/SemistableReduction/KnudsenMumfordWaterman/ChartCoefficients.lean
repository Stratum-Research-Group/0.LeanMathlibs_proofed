import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPointCoordinates

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem chartCoeffsOfCombination (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) (hMarkedPointDecompositionOnSimplex : MarkedPointDecompositionOnSimplex) : ChartCoeffsOfCombination := by
  intro n r D hD i ρ R hch ξ η hξ hη hfree
  classical
  set μ := D.markedPoint i ρ with hμd
  set p := ξ • μ + ∑ a ∈ R, η a • a with hpd
  have hρT : D.s.IsSimplex i ρ := hch.1.isTight
  have hρI : IsLinearIndep ρ := hD.simp i ρ hρT
  have hRρ : R ⊆ ρ := by
    rcases hch.2 with ⟨_, hR⟩ | ⟨_, b, _, _, hR⟩
    · rw [hR]
    · rw [hR]; exact erase_subset b ρ
  have hμc : μ ∈ finiteCone ρ := markedPointOf_mem_finiteCone D.M i ρ
  have hpc : p ∈ finiteCone ρ := add_mem_finiteCone_of_mem_of_mem (smul_mem_finiteCone_of_nonneg hξ hμc)
    (sum_mem_finiteCone R _ fun a ha => smul_mem_finiteCone_of_nonneg (hη a) (mem_finiteCone_of_mem_finset (hRρ ha)))
  obtain ⟨hx1, -, hxfree, hy, -, -, -⟩ := hMarkedPointDecompositionOnSimplex n r D hD i ρ hρT p hpc
  obtain ⟨hpoff, hpsum, -⟩ := coords_support_and_repr_of_mem_finiteCone hCo hMemConeIffSupportSubset hD hρT hpc
  set η' : RatVec (r i) → ℚ := fun a => if a ∈ R then η a else 0 with hη'd
  have hη'0 : ∀ a, 0 ≤ η' a := by
    intro a
    simp only [hη'd]
    split_ifs
    · exact hη a
    · exact le_refl _
  have hRsum : ∑ a ∈ R, η a • a = ∑ a ∈ ρ, η' a • a := by
    rw [← sum_subset hRρ (fun a _ haR => by simp [hη'd, haR])]
    apply sum_congr rfl
    intro a ha
    simp [hη'd, ha]
  rcases hch.2 with ⟨hnm, hRe⟩ | ⟨hm, b, hbρ, hb, hRe⟩
  · have hξ0 := hfree hnm
    have hx : D.markedCoeff i p = 0 := hxfree hnm
    have hpe : p = ∑ a ∈ ρ, η' a • a := by
      rw [hpd, hξ0, zero_smul, zero_add, hRsum]
    have hco : ∀ a ∈ ρ, D.coords i p a = η' a := coeffs_eq_of_sum_smul_eq_of_isLinearIndep hρI (hpsum.symm.trans hpe)
    refine ⟨hx.trans hξ0.symm, ?_, ?_⟩
    · intro a ha
      rw [hy a, hx, zero_mul, sub_zero, hco a (hRρ ha)]
      simp [hη'd, ha]
    · intro a haR
      rw [hy a, hx, zero_mul, sub_zero]
      by_cases haρ : a ∈ ρ
      · rw [hco a haρ]; simp [hη'd, haR]
      · exact hpoff a haρ
  · obtain ⟨hcoff, hcsum, -⟩ := coords_support_and_repr_of_mem_finiteCone hCo hMemConeIffSupportSubset hD hρT hμc
    have hpe : p = ∑ a ∈ ρ, (ξ * D.coords i μ a + η' a) • a := by
      calc p = ξ • μ + ∑ a ∈ ρ, η' a • a := by rw [hpd, hRsum]
        _ = ξ • (∑ a ∈ ρ, D.coords i μ a • a) + ∑ a ∈ ρ, η' a • a := by rw [← hcsum]
        _ = ∑ a ∈ ρ, (ξ * D.coords i μ a + η' a) • a := by
          rw [smul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro a _
          rw [smul_smul, add_smul]
    have hco : ∀ a ∈ ρ, D.coords i p a = ξ * D.coords i μ a + η' a :=
      coeffs_eq_of_sum_smul_eq_of_isLinearIndep hρI (hpsum.symm.trans hpe)
    have hbR : b ∉ R := by rw [hRe]; simp
    have hx : D.markedCoeff i p = ξ := by
      rw [hx1]
      unfold SubdivisionStepData.markedCoeffOn
      have hbs : b ∈ D.support i μ := by
        unfold SubdivisionStepData.support
        exact mem_filter.2 ⟨hρT.1 hbρ, hb⟩
      rw [dif_pos ⟨b, hbs⟩]
      apply le_antisymm
      · calc _ ≤ D.coords i p b / D.coords i μ b := inf'_le _ hbs
          _ = ξ := by
            rw [hco b hbρ]
            simp only [hη'd, if_neg hbR, add_zero]
            exact mul_div_cancel_right₀ ξ (ne_of_gt hb)
      · apply le_inf'
        intro a ha
        have ha' : 0 < D.coords i μ a := (mem_filter.1 ha).2
        have haρ : a ∈ ρ := by
          by_contra h
          rw [hcoff a h] at ha'
          exact lt_irrefl _ ha'
        rw [hco a haρ, le_div_iff₀ ha']
        have := hη'0 a
        linarith
    refine ⟨hx, ?_, ?_⟩
    · intro a haR
      rw [hy a, hx, hco a (hRρ haR)]
      simp [hη'd, haR, ← hμd]
    · intro a haR
      rw [hy a, hx]
      by_cases haρ : a ∈ ρ
      · rw [hco a haρ]; simp [hη'd, haR, ← hμd]
      · rw [hpoff a haρ, hcoff a haρ]; ring

end Desingularization.SemistableReduction.RationalConeComplexes
