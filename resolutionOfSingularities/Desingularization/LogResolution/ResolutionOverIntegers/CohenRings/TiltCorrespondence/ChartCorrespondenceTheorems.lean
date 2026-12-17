import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormPowEqTiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PolynomialValuationBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SplitPolynomialApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.WittVectorTeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceNearTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceOnTorus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondencePreservesPolydiscs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SupOverOneUnitsOfValued
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryConnectedAscent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartMonomialsPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.EtaleChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompleteNakayama
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.InjectivityOfEqualDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.SeparabilityOfJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UniqueEmbeddingBijectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.RegularParametersFlatDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartEquationQuotientRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianNormOfPolydiscSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltChartComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem existsTeichmullerApproximation : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTeichmullerApproximation V := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.hasTeichmullerApproximation V

theorem existsUniqueTeichmullerLift (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUniqueTeichmullerLift (p := p) (O := O) n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift n S

theorem teichmullerLiftIsChartLift (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLiftIsChartLift V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S

theorem distIsSymmetricUltrametric (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S)

theorem untiltNormPowEqTiltNorm (n : ℕ) (S : Type u) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltNormPowEqTiltNorm V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltNormPowEqTiltNorm_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLiftToWittVectors.{u, u} p n S) (existsTeichmullerApproximation V)
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)

theorem supBallNormPowEqTiltMaxNorm (n : ℕ) (S : Type u) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.upBallProperty_of_upProperty V n S (fun S₁ _ => untiltNormPowEqTiltNorm V (n + n) S₁) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V n S)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian

theorem correspondenceIffNearTeichmullerLift (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)

theorem everyPointCorrespondsToTilt (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.everyPointCorrespondsToTilt_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V) (teichmullerLiftIsChartLift V n S)

theorem correspondenceDistanceOfUniformNear (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfUniformNear V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceDistanceOfUniformNear_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (distIsSymmetricUltrametric V n S) (existsUniqueTeichmullerLift n S)
    (teichmullerLiftIsChartLift V n S) (correspondenceIffNearTeichmullerLift V n S)

theorem supOverOneUnitsGeCoeffUntilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupOverOneUnitsGeCoeffUntilt V :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supOverOneUnitsGeCoeffUntilt_of_untiltFieldIsValued V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)

end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem chartMonomialsFormPBasis (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ChartMonomialsFormPBasis p n S := by
  intro C s c
  classical
  by_cases hu : IsUnit (p : S)
  · refine ⟨0, ?_⟩
    rw [Ideal.span_singleton_eq_top.mpr hu]; trivial
  let I : Ideal S := Ideal.span {(p : S)}
  have : CharP (S ⧸ I) p := CharP.quotient S p (mem_nonunits_iff.mpr hu)
  let t : Fin n → S ⧸ I := fun i => Ideal.Quotient.mk I (C.coord i)
  have hall1 : ∀ c : S ⧸ I, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.IsFrobeniusMonomialExpansion p 1 t c := by
    intro c
    obtain ⟨x, hx, -⟩ := C.fpair.2.2 c
    unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.IsFrobeniusMonomialExpansion
    rw [pow_one]
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_of_forall_one p t hall1 s (Ideal.Quotient.mk I c)
  choose y hy using fun a => Ideal.Quotient.mk_surjective (I := I) (x a)
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx]
  simp only [map_sum, map_mul, map_pow, map_prod]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact (congrArg (fun z => z ^ p ^ s * ∏ i, t i ^ (a i : ℕ)) (hy a)).symm

end

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem existsSplitPolynomialApproximatingTilts_of_monicPolynomialsHaveRoots (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (n : ℕ) (S : Type w) [CommRing S] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsSplitPolynomialApproximatingTilts V n S :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsSplitPolynomialApproximatingTilts_of_pBasis V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC)
    (everyPointCorrespondsToTilt V n S) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltRingMonicHasRoot V) (chartMonomialsFormPBasis n S)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field κ]
  [CharP κ p] [Field Kb] [Algebra κ Kb] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)

theorem existsUntiltPointOfLiftOfBoundaryParameters : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUntiltPointOfLiftOfBoundaryParameters_of_valuation V Λ K κ Kb hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)

theorem existsChartLiftOfUntiltPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint V Λ K κ Kb hB :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K κ Kb hB

theorem existsTiltPointOfChartPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint V Λ K κ Kb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint V Λ K κ Kb

end

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p]

theorem existsTiltPointOfTubePoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint V κ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfTubePoint V κ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence
