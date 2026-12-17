import Desingularization.SemistableReduction.SeriesFamilies.GradingInvariance
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinUnitAndParam (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K') : Subalgebra k K' :=
  Algebra.adjoin k ((D.map i : Set K') ∪ {w, w⁻¹, μ})

def normalizedChart (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K') : Subalgebra k K' := Desingularization.LogRegularModels.normalization (adjoinUnitAndParam i D w μ)

variable (i : K →ₐ[k] K') (D : Subalgebra k K) (w μ : K')

theorem adjoinUnitAndParam_le_normalizedChart : adjoinUnitAndParam i D w μ ≤ normalizedChart i D w μ := le_normalize _

theorem map_mem_normalizedChart {d : K} (hd : d ∈ D) : i d ∈ normalizedChart i D w μ :=
  adjoinUnitAndParam_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨d, hd, rfl⟩)))

theorem unit_mem_normalizedChart : w ∈ normalizedChart i D w μ := adjoinUnitAndParam_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inr (by simp)))

theorem inv_unit_mem_normalizedChart : w⁻¹ ∈ normalizedChart i D w μ := adjoinUnitAndParam_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inr (by simp)))

theorem mu_mem_normalizedChart : μ ∈ normalizedChart i D w μ := adjoinUnitAndParam_le_normalizedChart i D w μ (Algebra.subset_adjoin (Or.inr (by simp)))

theorem zpow_unit_mem_normalizedChart (n : ℤ) : w ^ n ∈ normalizedChart i D w μ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem (unit_mem_normalizedChart i D w μ) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (inv_unit_mem_normalizedChart i D w μ) m

theorem isNormal_normalizedChart (hB : SubalgebraSpectrumProperties k) : BirationalAlgebra.IsNormal (normalizedChart i D w μ) := isNormal_normalize hB _

theorem adjoinUnitAndParam_le_of_mem {O : Subalgebra k K'} (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O) (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) :
    adjoinUnitAndParam i D w μ ≤ O := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hD y hy
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hw
    · exact hw'
    · exact hμ

theorem normalizedChart_le_of_isValuationSubalgebra (hB : SubalgebraSpectrumProperties k) {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) (hD : ∀ d ∈ D, i d ∈ O) (hw : w ∈ O)
    (hw' : w⁻¹ ∈ O) (hμ : μ ∈ O) : normalizedChart i D w μ ≤ O :=
  normalize_le_of_isValuationSubalgebra hB hO (adjoinUnitAndParam_le_of_mem i D w μ hD hw hw' hμ)

theorem fg_adjoinUnitAndParam (hD : D.FG) : (adjoinUnitAndParam i D w μ).FG := by
  unfold adjoinUnitAndParam
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact (hD.map i).sup (Subalgebra.fg_def.2 ⟨_, by simp, rfl⟩)

theorem spansFractionField_adjoinUnitAndParam (hDf : ∀ x : K, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ x = a / b)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : SpansFractionField (adjoinUnitAndParam i D w μ) := by
  intro x
  have htop : IntermediateField.adjoin k (adjoinUnitAndParam i D w μ : Set K') = ⊤ := by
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
  have hx : x ∈ IntermediateField.adjoin k (adjoinUnitAndParam i D w μ : Set K') := by
    rw [htop]
    trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isChart_normalizedChart (hNF : NormalizationFinite k) (hD : Desingularization.LogRegularModels.IsAffineChart D)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : Desingularization.LogRegularModels.IsAffineChart (normalizedChart i D w μ) :=
  (hNF (fg_adjoinUnitAndParam i D w μ hD.1) (spansFractionField_adjoinUnitAndParam i D w μ hD.2.1 hgen)).1

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
