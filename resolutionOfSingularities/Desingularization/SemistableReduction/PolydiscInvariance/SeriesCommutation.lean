import Desingularization.SemistableReduction.PolydiscInvariance.PushedPointCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isBoundedOnPolydisc_of_sumComm {α β : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : α → ℝ} {ρ' : β → ℝ} {F : MvPowerSeries (β ⊕ α) K} {t : ℝ}
    (h : IsBoundedOnPolydisc w (Sum.elim ρ ρ') (fun d => F (Finsupp.equivMapDomain (Equiv.sumComm α β) d)) t) :
    IsBoundedOnPolydisc w (Sum.elim ρ' ρ) F t := by
  have hd : ∀ d'' : β ⊕ α →₀ ℕ,
      Finsupp.equivMapDomain (Equiv.sumComm α β) (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'') = d'' := by
    intro d''
    ext i
    simp [Finsupp.equivMapDomain_apply]
  refine ⟨fun d'' => ?_, fun d'' => ?_⟩
  · have h1 := h.1 (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'')
    change F _ ∈ w.R at h1
    rw [hd] at h1
    exact h1
  · have h2 := h.2 (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'')
    change w.v (F _) * _ ≤ t at h2
    rw [hd] at h2
    have e : radiusPow (Sum.elim ρ ρ') (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'') = radiusPow (Sum.elim ρ' ρ) d'' := by
      unfold radiusPow
      rw [Finsupp.prod_equivMapDomain]
      apply Finsupp.prod_congr
      intro a _
      cases a <;> rfl
    rw [e] at h2
    exact h2

theorem regularCoord_mem {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (j : Fin Cr.c) : Cr.y j ∈ Cr.R := by
  have hy : Cr.y j ∈ Desingularization.LogRegularModels.nonUnits Cr.R := by
    rw [Cr.maxl]
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact hy.1

theorem residueCoord_mem {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (j : Fin Cr.d) : Cr.W j ∈ Cr.R := by
  have hW := Cr.res.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
  rw [MvPolynomial.aeval_X] at hW
  exact hW.1

theorem seriesCommute_of_preservesChart (hCB : TranslationBallCommutes k) (hRS : RegularChartLogCoordCorrespondence k) (hDeformationExtensionProperties : DeformationExtensionProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η)
    (q : SeriesAlgHom k K Cr.CoordinateIndex) (hb : IsCoordinateBall k q Cr.coord Cr.isMonomialIndex) {σ' : Type} [Finite σ'] (τ : SeriesAlgHom k K σ') (hτ : IsDeformation τ)
    (hkept : Cr.PreservesChart τ) : SeriesCommute Cr.R τ q := by
  have hqk := preservesChart_of_isCoordinateBall hRS hDeformationExtensionProperties Cr q hb
  have hsep : IsSeparablyGenerated k (Sum.elim Cr.coord (Empty.elim : Empty → K)) := fun f => by
    have h0 := hb.2.1 f
    have e : Set.range (Empty.elim : Empty → K) = ∅ := Set.range_eq_empty _
    rwa [Set.Sum.elim_range, e, Set.union_empty]
  have hxi : ∀ i, if Cr.isMonomialIndex i then MapsToUnitMultiple (Cr.R : Set K) τ (Cr.coord i) else HasCoeffsIn (Cr.R : Set K) (τ (Cr.coord i)) := by
    rintro (j | j | j)
    · simp only [LogCoordinateSystem.isMonomialIndex, LogCoordinateSystem.coord, Sum.elim_inl, if_true]
      exact hkept.2 j
    · simp only [LogCoordinateSystem.isMonomialIndex, LogCoordinateSystem.coord, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hkept.1 _ (regularCoord_mem Cr j)
    · simp only [LogCoordinateSystem.isMonomialIndex, LogCoordinateSystem.coord, Sum.elim_inr, Bool.false_eq_true, if_false]
      exact hkept.1 _ (residueCoord_mem Cr j)
  have hsc1 : MapsToUnitMultiple (Cr.R : Set K) τ 1 := by
    refine ⟨1, fun d => ?_, by simp, by simp⟩
    classical
    rw [coeff_one]
    split_ifs
    · exact Cr.R.one_mem
    · exact Cr.R.zero_mem
  exact hCB Cr.R Cr.R τ q Cr.coord Cr.isMonomialIndex (Empty.elim : Empty → K) 1 hτ hb.1 le_rfl hsep hb.2.2.2.1
    (fun b => b.elim) Cr.R.one_mem one_ne_zero
    (fun f hf d _ => ⟨coeff d (q f), hqk.1 f hf d, (one_mul _).symm⟩) hxi (fun b => b.elim) hsc1

end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
