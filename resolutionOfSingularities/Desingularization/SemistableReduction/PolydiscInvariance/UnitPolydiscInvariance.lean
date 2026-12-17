import Desingularization.SemistableReduction.PolydiscInvariance.SeriesCommutation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isInvariantUnderUnitPolydisc_pushedPoint (hB : SubalgebraSpectrumProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hCB : TranslationBallCommutes k) (hRS : RegularChartLogCoordCorrespondence k) (hDeformationExtensionProperties : DeformationExtensionProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K}
    (Cr : LogCoordinateSystem η) (q : SeriesAlgHom k K Cr.CoordinateIndex) (hb : IsCoordinateBall k q Cr.coord Cr.isMonomialIndex) {R : Subalgebra k K} {h : K} {m : ℝ}
    (P : PushDataWithSupport q η R h m) (hle : Cr.R ≤ R) (hfr : SpansFractionField R) {σ' : Type} [Finite σ'] (τ : SeriesAlgHom k K σ')
    (hτ : IsDeformation τ) (hfix : IsInvariantUnderUnitPolydisc η τ) (hkept : Cr.PreservesChart τ) : IsInvariantUnderUnitPolydisc (P.pushedPoint hWeightedBoundProperties hfr) τ := by
  obtain ⟨-, -, hfrC, -⟩ := hB.pt Cr.pt
  obtain ⟨g, hg1, hg2, hgf⟩ := seriesCommute_of_preservesChart hCB hRS hDeformationExtensionProperties Cr q hb τ hτ hkept
  have hρs : ∀ j : σ' ⊕ Cr.CoordinateIndex, (0 : ℝ) ≤ Sum.elim (fun _ : σ' => (1 : ℝ)) (fun _ : Cr.CoordinateIndex => m) j := by
    rintro (j | j)
    · exact zero_le_one
    · exact P.m0.le
  refine hWeightedBoundProperties.frac (A := Cr.R) τ (fun _ => zero_le_one) hτ ⟨le_top, fun x _ => ?_⟩ (fun f hf => ?_)
  · obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hfrC x
    exact ⟨a, ha, b, hb', (isUnitIn_top_iff (k := k) b).2 hb0, rfl⟩
  have hfR : f ∈ R := hle hf
  have b1 : IsBoundedOnPolydisc η (Sum.elim (fun _ : σ' => (1 : ℝ)) (fun _ : Cr.CoordinateIndex => m)) (compExpand τ q f) (gaussNormAtRadius q η m f) :=
    hWeightedBoundProperties.doubleSeries_of_preservesRadius P.radius_nonneg hfix (P.isBoundedOnPolydisc_gaussNormAtRadius f hfR)
  have bg : ∀ i, constantCoeff (g i) = 0 ∧
      IsBoundedOnPolydisc η (Sum.elim (fun _ : σ' => (1 : ℝ)) (fun _ : Cr.CoordinateIndex => m)) (g i) m := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply]; exact hg2 i 0 (by simp)
    · have k1 : IsBoundedOnPolydisc η (Sum.elim (fun _ : σ' => (1 : ℝ)) (fun _ : Cr.CoordinateIndex => (1 : ℝ))) (g i) 1 :=
        hWeightedBoundProperties.keeps Cr.cen (fun j => by cases j <;> exact ⟨zero_le_one, le_rfl⟩) (hg1 i).1
      have := hWeightedBoundProperties.schwarz (ρ := fun _ : σ' => (1 : ℝ)) (ρ' := fun _ : Cr.CoordinateIndex => (1 : ℝ)) (c := m)
        (fun _ => zero_le_one) (fun _ => zero_le_one) P.m0.le P.radius_le_one k1 (hg2 i)
      simp only [mul_one] at this; exact this
  have bx : ∀ i : σ', constantCoeff (X (Sum.inl i) : MvPowerSeries (σ' ⊕ Cr.CoordinateIndex) K) = 0 ∧
      IsBoundedOnPolydisc η (Sum.elim (fun _ : σ' => (1 : ℝ)) (fun _ : Cr.CoordinateIndex => m)) (X (Sum.inl i)) 1 := by
    intro i
    refine ⟨by simp, ?_⟩
    have := (hWeightedBoundProperties.const (w := η) hρs).2 (Sum.inl i)
    simpa using this
  have hs := hWeightedBoundProperties.subst (c := Sum.elim (fun i => X (Sum.inl i)) g) hρs hρs b1 (fun j => by
    rcases j with i | i
    · exact bx i
    · exact bg i)
  rw [← hgf f] at hs
  have hs2 := isBoundedOnPolydisc_of_sumComm hs
  have hd := (hWeightedBoundProperties.dbl_iff (w := η) (ρ := fun _ : Cr.CoordinateIndex => m) (ρ' := fun _ : σ' => (1 : ℝ)) q τ).1 hs2
  refine ⟨fun _ => trivial, fun d => ?_⟩
  have hcR : coeff d (τ f) ∈ R := hle (hkept.1 f hf d)
  rw [PushDataWithSupport.pushedPoint_toFun, PushDataWithSupport.pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hcR, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hfR, radiusPow_const, one_pow, mul_one]
  refine gaussNorm_le_of_isBoundedOnPolydisc ⟨fun e => (hd e d).1, fun e => ?_⟩
  have := (hd e d).2
  rw [radiusPow_const (r := 1), one_pow, mul_one] at this
  exact this

end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
