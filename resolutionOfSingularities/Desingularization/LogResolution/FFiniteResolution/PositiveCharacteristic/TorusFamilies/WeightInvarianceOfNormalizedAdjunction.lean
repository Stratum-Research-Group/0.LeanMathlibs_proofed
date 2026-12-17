import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedUnitAndElementAdjunction
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K')

theorem isInvariant_weight_normalizedAdjoin {G : TorusGrading k K' 1} (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) (hGr : GradedSubalgebraProperties k)
    (hNI : NormalizationInvariant k) (hD : GlobalPresentations.IsAffineChart D) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {e e' : ℤ} (hw : HasWeight i μ e w) (hw' : HasWeight i μ e' w⁻¹) : G.IsGradedSubalgebra (normalizedAdjoinUnitAndElem i D w μ) := by
  have hAp : G.IsGradedSubalgebra (adjoinUnitAndElem i D w μ) := by
    apply hGr.adjoin (isGradedSubalgebra_map hG D)
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact isHomogeneous_of_hasWeight hG hw
    · exact isHomogeneous_of_hasWeight hG hw'
    · exact isHomogeneous_of_hasWeight hG (e := 1) ⟨1, by simp⟩
  exact hNI hAp (fg_adjoinUnitAndElem i D w μ hD.1) (isFractionSubalgebra_adjoinUnitAndElem i D w μ hD.2.1 hgen)

theorem mem_of_map_mem_normalizedAdjoinUnitAndElem (hB : SubalgebraSpecProperties k) (hD : GlobalPresentations.IsAffineChart D) {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (hcD : c⁻¹ ∈ D) (hwd : w = μ ^ M * i c)
    (h4 : (GlobalPresentations.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹}))).comap i = GlobalPresentations.normalization D)
    {y : K} (hy : i y ∈ normalizedAdjoinUnitAndElem i D w μ) : y ∈ D := by
  have hle : normalizedAdjoinUnitAndElem i D w μ ≤ GlobalPresentations.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹})) := by
    apply normalization_le_normalization_of_forall_valuation hB
    intro O hO hOle
    have hDO : ∀ d ∈ D, i d ∈ O := fun d hd =>
      hOle (Algebra.subset_adjoin (Or.inl ⟨d, hd, rfl⟩))
    have hwO : w ∈ O := hOle (Algebra.subset_adjoin (Or.inr (by simp)))
    have hwiO : w⁻¹ ∈ O := hOle (Algebra.subset_adjoin (Or.inr (by simp)))
    have hμO : μ ∈ O := by
      apply mem_of_pow_mem_of_isNormal (hB.val hO).2.1 hM
      have hic : i c ≠ 0 := (map_ne_zero i).2 hc
      have hpow : μ ^ M = w * i c⁻¹ := by rw [hwd, map_inv₀]; field_simp
      rw [hpow]
      exact mul_mem hwO (hDO _ hcD)
    exact adjoinUnitAndElem_le_of_mem i D w μ hDO hwO hwiO hμO
  have hmem := hle hy
  have hy' : y ∈ (GlobalPresentations.normalization (Algebra.adjoin k (i '' (D : Set K) ∪ {w, w⁻¹}))).comap i := hmem
  rw [h4, normalization_eq_self_of_isAffineChart hD] at hy'
  exact hy'

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
