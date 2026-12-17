import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinUnitAndMu (i : K →ₐ[k] K') (D : Subalgebra vk.integer K) (w μ : K') : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((D.map (i.restrictScalars vk.integer) : Set K') ∪ {w, w⁻¹, μ})

def normalizedChart (i : K →ₐ[k] K') (D : Subalgebra vk.integer K) (w μ : K') : Subalgebra vk.integer K' := GlobalPrincipalization.normalization (adjoinUnitAndMu i D w μ)

variable (i : K →ₐ[k] K') (D : Subalgebra vk.integer K) (w μ : K')

theorem adjoinUnitAndMu_le_normalizedChart : adjoinUnitAndMu i D w μ ≤ normalizedChart i D w μ := le_normalization _

theorem map_mem_normalizedChart {d : K} (hd : d ∈ D) : i d ∈ normalizedChart i D w μ :=
  adjoinUnitAndMu_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨d, hd, rfl⟩)))

theorem unit_mem_normalizedChart : w ∈ normalizedChart i D w μ := adjoinUnitAndMu_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inr (by simp)))

theorem inv_unit_mem_normalizedChart : w⁻¹ ∈ normalizedChart i D w μ := adjoinUnitAndMu_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inr (by simp)))

theorem mu_mem_normalizedChart : μ ∈ normalizedChart i D w μ := adjoinUnitAndMu_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inr (by simp)))

theorem zpow_unit_mem_normalizedChart (n : ℤ) : w ^ n ∈ normalizedChart i D w μ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem (unit_mem_normalizedChart i D w μ) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (inv_unit_mem_normalizedChart i D w μ) m

theorem isNormal_normalizedChart (hB : SpecLocalizationProperties vk) : CommutativeAlgebra.IsNormal (normalizedChart i D w μ) := isNormal_normalization hB _

theorem adjoinUnitAndMu_le {O : Subalgebra vk.integer K'} (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O) (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) :
    adjoinUnitAndMu i D w μ ≤ O := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hD y hy
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hw
    · exact hw'
    · exact hμ

theorem normalizedChart_le_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K'} (hO : IsValuationSubalgebra O) (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O)
    (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) : normalizedChart i D w μ ≤ O :=
  normalization_le_of_isValuationSubalgebra hB hO (adjoinUnitAndMu_le i D w μ hD hw hw' hμ)

theorem fg_adjoinUnitAndMu (hD : D.FG) : (adjoinUnitAndMu i D w μ).FG := by
  unfold adjoinUnitAndMu
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact (hD.map (i.restrictScalars vk.integer)).sup (Subalgebra.fg_def.2 ⟨_, by simp, rfl⟩)

theorem isFractionSubalgebra_adjoinUnitAndMu (hDf : ∀ x : K, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ x = a / b)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : IsFractionSubalgebra (adjoinUnitAndMu i D w μ) := by
  intro x
  have htop : IntermediateField.adjoin k (adjoinUnitAndMu i D w μ : Set K') = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | hy)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hDf z
      rw [map_div₀]
      refine div_mem (IntermediateField.subset_adjoin k _ ?_) (IntermediateField.subset_adjoin k _ ?_)
      · exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩))
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inr (by simp)))
  have hx : x ∈ IntermediateField.adjoin k (adjoinUnitAndMu i D w μ : Set K') := by
    rw [htop]
    trivial
  have hle : IntermediateField.adjoin k (adjoinUnitAndMu i D w μ : Set K') ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.fractionIntermediateField (adjoinUnitAndMu i D w μ) :=
    IntermediateField.adjoin_le_iff.2 fun y hy => ⟨y, hy, 1, one_mem _, one_ne_zero, by rw [div_one]⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.mem_fractionIntermediateField_iff.1 (hle hx)

theorem isAffineChart_normalizedChart (hNF : NormalizationFinite vk) (hD : GlobalPrincipalization.IsAffineChart D)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : GlobalPrincipalization.IsAffineChart (normalizedChart i D w μ) :=
  (hNF (fg_adjoinUnitAndMu i D w μ hD.1) (isFractionSubalgebra_adjoinUnitAndMu i D w μ hD.2.1 hgen)).1

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
