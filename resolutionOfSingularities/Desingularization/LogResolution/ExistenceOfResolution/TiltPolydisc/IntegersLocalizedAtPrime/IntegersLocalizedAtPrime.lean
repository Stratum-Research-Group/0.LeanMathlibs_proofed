import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryTubesChart
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.EvaluationSeminorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.TeichmullerCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.OverPerfectField
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPointOverCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.PointAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoherentTiltPairs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecializationCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.IntegersLocalizedAtPrime
section
universe u

section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.span_prime_isPrime (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.LiftedLocalization (p : ℕ) [Fact p.Prime] : Type u := ULift.{u} (Localization.AtPrime (Ideal.span {(p : ℤ)}))

section
variable (p : ℕ) [hp : Fact p.Prime]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.localization_isDiscreteValuationRing : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (show Ideal.span {(p : ℤ)} ≠ ⊥ by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.out.ne_zero) _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedLocalization_isDomain : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.LiftedLocalization.{u} p) := MulEquiv.isDomain _ (ULift.ringEquiv.toMulEquiv)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedLocalization_isDiscreteValuationRing : IsDiscreteValuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.LiftedLocalization.{u} p) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (ULift.ringEquiv (R := Localization.AtPrime (Ideal.span {(p : ℤ)}))).symm

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.localization_charZero : CharZero (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  charZero_of_injective_algebraMap (R := ℤ) (IsLocalization.injective (M := (Ideal.span {(p : ℤ)}).primeCompl) _
    (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)})))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedLocalization_charZero : CharZero (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.LiftedLocalization.{u} p) :=
  ⟨fun m n h => Nat.cast_injective (R := Localization.AtPrime (Ideal.span {(p : ℤ)})) (by
    have h' := congrArg ULift.down h
    rwa [ULift.down_natCast, ULift.down_natCast] at h')⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_perfectField : PerfectField (ULift.{u} (ZMod p)) := PerfectField.ofFinite

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_nat_surjective (a : ULift.{u} (ZMod p)) : ∃ n : ℕ, (n : ULift.{u} (ZMod p)) = a :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.natCast_surjective_ulift_zmod p a

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.boundary_tubes_chart_of_dvr (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [CharZero Λ] [Field kb] [PerfectField kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ)
    (hM : IsLocalization M Λ) [CharP kb p] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb :=
  haveI := hM
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundary_tubes_chart_of_axioms V Λ kb M hkb hF1
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.chartAxioms Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.gradingProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.varietyProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.normalizedBlowupProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.valuativePointProperties Λ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesSpecializationCriterion_of_modelProperties Λ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.chartAxioms Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.varietyProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.idealSheafProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.integralClosureProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.normalizedBlowupProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.valuativePointProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.modelProperties Λ))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.integralClosureProperties Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.valuativeCriterion Λ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.chartAxioms kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.gradingProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.varietyProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.normalizedBlowupProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.valuativePointProperties kb)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesSpecializationCriterion_of_modelProperties kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.chartAxioms kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.varietyProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.idealSheafProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.integralClosureProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.normalizedBlowupProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.valuativePointProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.modelProperties kb))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.integralClosureProperties kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.valuativeCriterion kb)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.IntegersLocalizedAtPrime
