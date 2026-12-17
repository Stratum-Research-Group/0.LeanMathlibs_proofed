import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupCenter
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRingInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NewtonLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.QuotientToUntilt
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.TiltEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubring
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubringSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UntiltNormLink
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltRingNorm_eq_one_of_isUnit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {u : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ} (hu : IsUnit u) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u = 1 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have h1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ) hc
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V _ hN hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltRingNorm_one V hξ] at h1
  have hle : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ y ≤ 1 := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN hξ]
    exact (hN _ hξ).2.2.2.2.2.1 x
  refine le_antisymm (hle u) ?_
  calc (1 : NNReal) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ c := h1.symm
    _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u * 1 := mul_le_mul_of_nonneg_left (hle c) zero_le'
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltNorm_link (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (Del : S') (μ : Fin D.n → ℕ) (hS1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C' L Lb A' σ' z δ f₀ Del μ)
    [hz : (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime]
    [IsDomain (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))))]
    [IsIntegrallyClosed (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))))]
    (ιK : K →+* FractionRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))))
    (h0 : ∀ r : Λ, ∃ b, ιK (algebraMap Λ K r) = algebraMap _ _ b)
    (hι : Function.Surjective D.ι)
    (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s →
      ιK x = algebraMap _ (FractionRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))))
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z (L.Φ s)))
    (φ : R →+* Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ)
    (hT : ∀ f ∈ T, f ∈ D.R) (fo : K) (hTB : ∀ f ∈ T, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) (hfoR : fo ∈ D.R) (so : D.S)
    (hso : D.ι ⟨fo, hfoR⟩ = Ideal.Quotient.mk _ so) (vv : S')
    (hvso : L.Φ so * vv - ∏ l, C'.coord l ^ δ l ∈ Ideal.span {C'.equation p})
    (hR0 : R = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hι hιK T fo hTB)
    (x0 : Fin C'.xs.card → R)
    (hx0 : ∀ l, ∃ w, IsUnit w ∧ φ (x0 l) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z (C'.coord (C'.xs.orderEmbOfFin rfl l)) * w) :
    ∀ (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R' : Subalgebra Λ K) (Rb' : Subalgebra kb Kb), D.Corresponds V P' τP' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) P' R' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (Tb : Set Kb))) τP' Rb' → R ≤ R' →
      ∀ l, P'.seminorm ((x0 l : R) : K) = τP'.seminorm ((σ' (C'.coord (C'.xs.orderEmbOfFin rfl l)) : A') : Kb) := by
  intro P' τP' R' Rb' hCU hU hT' hRR l
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R := hset.2.2.2.1
  obtain ⟨j, j', τ', hjP, hL', hD', hsp, hcg, hu1, hlog⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_newtonLift V hAC hTC F Fb red D T Tb P τP R Rb hset C' L Lb A' σ' z δ f₀ Del μ hS1 P' τP' R' Rb' hCU hU hT' hRR
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j' (C'.equation p))) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.isDomain_untiltRing V hD'
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hzP, -, hFz, -, -, -, hδ, -⟩, -⟩, -⟩ := hS1
  haveI := hzP
  have hu : ∀ m, m ∉ z → IsUnit (Ideal.Quotient.mk (Ideal.span {j' (C'.equation p)}) (j' m)) :=
    fun m hm => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnit_mk_of_untiltNorm_eq_one V C' j' hD' m (hu1 m hm)
  set θ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntiltOfUnits V C' z hFz j' hu with hθdef
  have hθ : ∀ y, θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z y) = Ideal.Quotient.mk _ (j' y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntiltOfUnits_apply V C' z hFz j' hu
  have hlq0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z (C'.equation p) = 0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hδne : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) ≠ 0 := by
    rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod V hD']
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hD']
    by_cases hl : l ∈ C'.xs
    · obtain ⟨w, hw, he⟩ := hL'.1 l hl
      obtain ⟨hT0, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN _ hD'
      refine pow_ne_zero _ ?_
      rw [he, hmul, hT0, hunit w hw, mul_one]
      intro h0
      apply hL'.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [V.eq_zero _ h0, zero_pow (Nat.one_le_iff_ne_zero.1 (C'.α_pos l hl))]
    · rw [hδ l hl, pow_zero]
      exact one_ne_zero
  have hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hι hιK)
      ⟨fo, hfoR⟩)) ≠ 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom_chartSubalgebra D C' L _ ιK h0 hι hιK ⟨fo, hfoR⟩ so hso]
    intro h0'
    have hψ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z (L.Φ so * vv - ∏ l, C'.coord l ^ δ l) = 0 := by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hvso
      rw [← hc, map_mul, hlq0, mul_zero]
    rw [map_sub, map_mul] at hψ0
    have h2 := congrArg θ hψ0
    rw [map_sub, map_mul, h0', zero_mul, zero_sub, map_zero, neg_eq_zero, hθ] at h2
    exact hδne (((hN _ hD').2.2.2.2.1 _).2 (Ideal.Quotient.eq_zero_iff_mem.1 h2))
  have hmem : ((x0 l : R) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hι hιK T fo hTB := hR0 ▸ (x0 l).2
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_localization V D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hι hιK j' θ T fo hTB hB hCR hT hfoR hfoθ hmem
  have hxS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hι hιK T fo hTB hmem
  obtain ⟨-, hval⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_localization_eq_untiltRingNorm_of_congr V D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hι hιK j' hD' θ hθ P' j hjP hsp hcg hx hxS
  rw [hval]
  have hph : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨_, hxS⟩ = φ (x0 l) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom_eq ιK h0 (hφ.1 (x0 l)).symm
  obtain ⟨w, hw, hxw⟩ := hx0 l
  rw [hph, hxw, map_mul, hθ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V _ hN hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltRingNorm_eq_one_of_isUnit V hD' (hw.map θ), mul_one,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN hD']
  exact hlog _ (C'.xs.orderEmbOfFin_mem rfl l)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UntiltNormLink
