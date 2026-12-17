import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.CenterOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

universe u

theorem existsTubePointOfChartLift (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsTubePointOfChartLift Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs c u _ R' hR' hNU j τ hL hD hres
  have := hW.noeth
  have : FaithfulSMul Λ K := (faithfulSMul_iff_algebraMap_injective Λ K).2 (Function.Injective.of_comp
    (f := algebraMap K K') (by
      rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]; exact FaithfulSMul.algebraMap_injective Λ K'))
  obtain ⟨q, hq, rfl⟩ := hR'
  obtain ⟨P, hP, hLO⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_untiltPoint_mem_untiltTube_isChartLift X'.F
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) F₀.algebraMap_mem_boundaryIdeal X') V hs.2.2.2 c j τ hL hD
  refine ⟨P, hP, hLO, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LocalizationCenter.isCenter_localizationAt_of_seminorm_lt_one_iff c hLO q fun a => ?_⟩
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
  have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hLO a s' hs'
  rw [show P.seminorm (a : K') = _ from e, NNReal.coe_lt_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.norm_lt_one_iff_valuation_constantCoeff_lt_one P.dist, hres, hs', ← hNU,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LocalizationCenter.mem_nonUnitsIn_localizationAt_iff c.A q hq]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
