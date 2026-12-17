import Desingularization.SemistableReduction.SeriesFamilies.NormalizedChart
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K')

theorem invariant_normalizedChart_of_hasMuWeight {G : Desingularization.LogRegularModels.TorusGrading k K' 1} (hG : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) (hGr : GradingProperties k)
    (hNI : NormalizationInvariant k) (hD : Desingularization.LogRegularModels.IsAffineChart D) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {e e' : ℤ} (hw : HasMuWeight i μ e w) (hw' : HasMuWeight i μ e' w⁻¹) : G.IsInvariant (normalizedChart i D w μ) := by
  have h1 : G.IsInvariant (adjoinUnitAndParam i D w μ) := by
    apply hGr.adjoin (gradingInvariant_map hG D)
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact isHomogeneous_of_hasMuWeight hG hw
    · exact isHomogeneous_of_hasMuWeight hG hw'
    · exact isHomogeneous_of_hasMuWeight hG (e := 1) ⟨1, by simp⟩
  exact hNI h1 (fg_adjoinUnitAndParam i D w μ hD.1) (spansFractionField_adjoinUnitAndParam i D w μ hD.2.1 hgen)

theorem mem_of_map_mem_normalizedChart (hB : SubalgebraSpectrumProperties k) (hD : Desingularization.LogRegularModels.IsAffineChart D) {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (hcD : c⁻¹ ∈ D) (hwd : w = μ ^ M * i c)
    (h4 : (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹}))).comap i = Desingularization.LogRegularModels.normalization D)
    {y : K} (hy : i y ∈ normalizedChart i D w μ) : y ∈ D := by
  have hle : normalizedChart i D w μ ≤ Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹})) := by
    apply normalize_le_normalize_of_forall_valuation hB
    intro O hO hle
    have hD' : ∀ d ∈ D, i d ∈ O := fun d hd => hle (Algebra.subset_adjoin (Or.inl ⟨d, hd, rfl⟩))
    have hw1 : w ∈ O := hle (Algebra.subset_adjoin (Or.inr (by simp)))
    have hw2 : w⁻¹ ∈ O := hle (Algebra.subset_adjoin (Or.inr (by simp)))
    have hμ : μ ∈ O := by
      apply mem_of_pow_mem_of_isNormal (hB.val hO).2.1 hM
      have hic : i c ≠ 0 := (map_ne_zero i).2 hc
      have : μ ^ M = w * i c⁻¹ := by rw [hwd, map_inv₀]; field_simp
      rw [this]; exact mul_mem hw1 (hD' _ hcD)
    exact adjoinUnitAndParam_le_of_mem i D w μ hD' hw1 hw2 hμ
  have := hle hy
  have h' : y ∈ (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹}))).comap i := this
  rw [h4, normalize_eq_self_of_isChart hD] at h'
  exact h'

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
