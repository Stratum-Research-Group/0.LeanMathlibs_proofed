import Desingularization.SemistableReduction.PolydiscInvariance.UnitPolydiscInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u
variable (k : Type u) [Field k]

theorem exists_isGaussPointOfBall (hB : SubalgebraSpectrumProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hSA : CoeffSpanProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k)
    (hML : LogCharts.TaylorStableIdealMonomial k) (hCB : TranslationBallCommutes k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (q : SeriesAlgHom k K C.CoordinateIndex) (R : Subalgebra k K) (h : K) (m : ℝ), IsCoordinateBall k q C.coord C.isMonomialIndex →
    (∀ i, Desingularization.LogRegularModels.IsUnitIn η.R (C.x i)) → C.R ≤ R → IsPoint R → η.HasCenter R → h ∈ R → Desingularization.LogRegularModels.IsUnitIn η.R h → PreservesCoeffs (rescaleSeries (fun _ => h) q) R →
    0 < m → m < η.v h ^ 2 → ∃ η₁, IsGaussPointOfBall η q R m η₁ ∧ η₁.HasCenter R ∧ IsInvariantUnderPolydisc η₁ (fun _ => m) q ∧
      (∀ f ∈ R, f ≠ 0 → h / f ∈ R → η₁.v f = η.v f) ∧
      (IsLocalizationOf R η.R → ¬ IsInvariantUnderPolydisc η (fun _ => m) q → ∀ m', m < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q) ∧
      ∀ {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ), IsDeformation τ → IsInvariantUnderUnitPolydisc η τ → C.PreservesChart τ → IsInvariantUnderUnitPolydisc η₁ τ := by
  intro K _ _ η Cr q R h m hb hx hle hpt hcen hh hU hkeep hm0 hmh
  obtain ⟨-, -, hfr, -⟩ := hB.pt hpt
  have hm1 := le_one_of_lt_toFun_sq hcen hh hmh
  have P : PushDataWithSupport q η R h m := pushDataWithSupport_of_preservesCoeffs hb.1 hcen hh hU hkeep hm0 hmh
    (fun f hf hf0 => exists_toFun_coeff_pos hB hWeightedBoundProperties hRS hSA hDeformationExtensionProperties hK hML Cr q hb hx hcen hU hkeep hm0 hm1 hf hf0)
  refine ⟨P.pushedPoint hWeightedBoundProperties hfr, ⟨rfl, fun f hf => ?_⟩, P.pushedPoint_hasCenter hWeightedBoundProperties hfr hcen, P.isInvariantUnderPolydisc_pushedPoint hWeightedBoundProperties hSA hDeformationExtensionProperties hb hfr,
    fun f hf hf0 hdf => ?_, fun hloc hnf m' hmm hf1 => P.not_isInvariantUnderPolydisc_pushedPoint_of_lt hWeightedBoundProperties hSA hDeformationExtensionProperties hb hfr hloc hnf m' hmm hf1,
    fun τ hτ hfix hkept => isInvariantUnderUnitPolydisc_pushedPoint hB hWeightedBoundProperties hCB hRS hDeformationExtensionProperties Cr q hb P hle hfr τ hτ hfix hkept⟩
  · rw [PushDataWithSupport.pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hf]
    refine ⟨P.isBoundedOnPolydisc_gaussNormAtRadius f hf, ?_⟩
    obtain ⟨d, hd⟩ := P.exists_gaussNormTerm_eq_gaussNormAtRadius f hf
    exact ⟨d, by rw [← hd, gaussNormTerm, radiusPow_const]⟩
  · rw [PushDataWithSupport.pushedPoint_toFun, P.valueOfFraction_eq_gaussNormAtRadius hWeightedBoundProperties hfr hf, P.gaussNormAtRadius_eq_of_div_mem f hf hf0 hdf]

end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
