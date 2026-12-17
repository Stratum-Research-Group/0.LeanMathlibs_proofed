import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartLiftTeichmuller
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UntiltPointOfTiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_zero (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  unfold untiltNorm
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero _⟩) bot_le
  show (0 : WittVector p O) ∈ Ideal.span _
  exact Submodule.zero_mem _

theorem corresponds_of_isTiltPoint_of_isTeichmullerLift (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O)
    (j : S →+* WittVector p O) (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ j) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V C j τ := by
  refine ⟨ht, fun i _ => ?_, fun s => ?_⟩
  · rw [hj.2 i, sub_self, untiltNorm_zero]
    exact bot_le
  · have hFF : j (C.definingEquation p) = (p : WittVector p O) - WittVector.teichmuller p (boundaryMonomialAt C τ) * j C.g := by
      simp [StrictLogChart.definingEquation, StrictLogChart.monomial, boundaryMonomialAt, map_prod, hj.2]
    have hp : (p : WittVector p O) ∈
        Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
      have e : (p : WittVector p O) = j (C.definingEquation p) + WittVector.teichmuller p (boundaryMonomialAt C τ) * j C.g := by
        rw [hFF]; ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ?_
      rw [mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hk : j s - WittVector.teichmuller p (τ s) ∈ Ideal.span {(p : WittVector p O)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub]
      have h1 : WittVector.constantCoeff (j s) = τ s := RingHom.congr_fun hj.1 s
      rw [h1, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
    exact (Ideal.span_singleton_le_iff_mem _).2 hp hk
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UntiltPointOfTiltPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

theorem untiltPointOfTiltOfDoubleChart : ExistsUntiltPointOfTiltPoint.{u} := by
  intro p _ O _ _ _ Vp Λ K kb Kb _ _ _ _ _ _ red m t ⟨_, _, e, s, φ, hB⟩ hAC D τ hτ
  obtain ⟨j, hj, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) D.n D.S D.C τ
  have hL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift Vp D.n D.S D.C τ j hτ hj
  obtain ⟨P, hP⟩ := existsUntiltPointOfLiftOfBoundaryParameters_of_valuation Vp Λ K kb Kb hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hAC D j _ hL.1 hL.2
  exact ⟨P, j, hP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UntiltPointOfTiltPoint.corresponds_of_isTiltPoint_of_isTeichmullerLift Vp D.C τ j hτ hj⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint
