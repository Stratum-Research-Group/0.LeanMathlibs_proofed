import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GradedSubalgebras
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinUnitAndElem (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K') : Subalgebra k K' :=
  Algebra.adjoin k ((D.map i : Set K') ∪ {w, w⁻¹, μ})

def normalizedAdjoinUnitAndElem (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K') : Subalgebra k K' := GlobalPresentations.normalization (adjoinUnitAndElem i D w μ)

variable (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K')

theorem adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem : adjoinUnitAndElem i D w μ ≤ normalizedAdjoinUnitAndElem i D w μ := le_normalization _

theorem map_mem_normalizedAdjoinUnitAndElem {d : K} (hd : d ∈ D) : i d ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨d, hd, rfl⟩))

theorem unit_mem_normalizedAdjoinUnitAndElem : w ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inr (by simp))

theorem inv_unit_mem_normalizedAdjoinUnitAndElem : w⁻¹ ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inr (by simp))

theorem elem_mem_normalizedAdjoinUnitAndElem : μ ∈ normalizedAdjoinUnitAndElem i D w μ := by
  apply adjoinUnitAndElem_le_normalizedAdjoinUnitAndElem i D w μ
  exact Algebra.subset_adjoin (Or.inr (by simp))

theorem unit_zpow_mem_normalizedAdjoinUnitAndElem (n : ℤ) : w ^ n ∈ normalizedAdjoinUnitAndElem i D w μ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem (unit_mem_normalizedAdjoinUnitAndElem i D w μ) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ) m

theorem isNormal_normalizedAdjoinUnitAndElem (hB : SubalgebraSpecProperties k) : BirationalSubalgebras.IsNormal (normalizedAdjoinUnitAndElem i D w μ) := isNormal_normalization hB _

theorem adjoinUnitAndElem_le_of_mem {O : Subalgebra k K'} (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O) (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) :
    adjoinUnitAndElem i D w μ ≤ O := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hD y hy
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hw
    · exact hw'
    · exact hμ

theorem normalizedAdjoinUnitAndElem_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O)
    (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) : normalizedAdjoinUnitAndElem i D w μ ≤ O :=
  normalization_le_of_isValuationSubalgebra hB hO (adjoinUnitAndElem_le_of_mem i D w μ hD hw hw' hμ)

theorem fg_adjoinUnitAndElem (hD : D.FG) : (adjoinUnitAndElem i D w μ).FG := by
  unfold adjoinUnitAndElem
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact (hD.map i).sup (Subalgebra.fg_def.2 ⟨_, by simp, rfl⟩)

theorem isFractionSubalgebra_adjoinUnitAndElem (hDf : ∀ x : K, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ x = a / b)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : IsFractionSubalgebra (adjoinUnitAndElem i D w μ) := by
  intro x
  have htop : IntermediateField.adjoin k (adjoinUnitAndElem i D w μ : Set K') = ⊤ := by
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
  have hx : x ∈ IntermediateField.adjoin k (adjoinUnitAndElem i D w μ : Set K') := by
    rw [htop]
    trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isAffineChart_normalizedAdjoinUnitAndElem (hNF : NormalizationFinite k) (hD : GlobalPresentations.IsAffineChart D)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : GlobalPresentations.IsAffineChart (normalizedAdjoinUnitAndElem i D w μ) :=
  (hNF (fg_adjoinUnitAndElem i D w μ hD.1) (isFractionSubalgebra_adjoinUnitAndElem i D w μ hD.2.1 hgen)).1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
