import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (D : Subalgebra vk.integer K) (w μ : K')

theorem isHomogeneousSubalgebra_normalizedChart {G : TorusGrading vk K' 1} (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (hGr : GradedSubalgebraProperties vk)
    (hNI : NormalizationGradingInvariant vk) (hD : GlobalPrincipalization.IsAffineChart D) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {e e' : ℤ} (hw : HasWeight i μ e w) (hw' : HasWeight i μ e' w⁻¹) : G.IsHomogeneousSubalgebra (normalizedChart i D w μ) := by
  have hA : G.IsHomogeneousSubalgebra (adjoinUnitAndMu i D w μ) := by
    apply hGr.adjoin (isHomogeneousSubalgebra_map hG D)
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact isHomogeneous_of_hasWeight hG hw
    · exact isHomogeneous_of_hasWeight hG hw'
    · exact isHomogeneous_of_hasWeight hG (e := 1) ⟨1, by simp⟩
  exact hNI hA (fg_adjoinUnitAndMu i D w μ hD.1) (isFractionSubalgebra_adjoinUnitAndMu i D w μ hD.2.1 hgen)

theorem mem_of_map_mem_normalizedChart (hB : SpecLocalizationProperties vk) (hD : GlobalPrincipalization.IsAffineChart D) {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (hcD : c⁻¹ ∈ D) (hwd : w = μ ^ M * i c)
    (h4 : (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (D : Set K) ∪ {w, w⁻¹}))).comap (i.restrictScalars vk.integer) = GlobalPrincipalization.normalization D)
    {y : K} (hy : i y ∈ normalizedChart i D w μ) : y ∈ D := by
  have hle : normalizedChart i D w μ ≤ GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (D : Set K) ∪ {w, w⁻¹})) := by
    apply normalization_le_normalization_of_forall hB
    intro O hO hsub
    have hD' : ∀ d ∈ D, i d ∈ O := fun d hd => hsub (Algebra.subset_adjoin (Or.inl ⟨d, hd, rfl⟩))
    have hw1 : w ∈ O := hsub (Algebra.subset_adjoin (Or.inr (by simp)))
    have hw2 : w⁻¹ ∈ O := hsub (Algebra.subset_adjoin (Or.inr (by simp)))
    have hμ : μ ∈ O := by
      apply mem_of_pow_mem_of_isNormal (hB.val hO).2.1 hM
      have hic : i c ≠ 0 := (map_ne_zero i).2 hc
      have hpow : μ ^ M = w * i c⁻¹ := by rw [hwd, map_inv₀]; field_simp
      rw [hpow]
      exact mul_mem hw1 (hD' _ hcD)
    exact adjoinUnitAndMu_le i D w μ hD' hw1 hw2 hμ
  have hmem := hle hy
  have h' : y ∈ (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (D : Set K) ∪ {w, w⁻¹}))).comap (i.restrictScalars vk.integer) := hmem
  rw [h4, normalization_eq_self_of_isAffineChart hD] at h'
  exact h'

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
