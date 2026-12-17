import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ]

def HasRelativeResolutionOfEffectiveDimLE (n : ℕ) : Prop := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE κ n

def HasPointwiseSeeingAndReductionOfDimLE (n : ℕ) : Prop := ∀ A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame κ, A.effectiveDim ≤ n → A.PointwiseRelativeSeeing ∧ ∀ ν, A.PointwiseLogOrderReduction ν

def ExistsStableLogRefinementPrincipalAtCenter : Prop :=
  ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame κ) s J, A.IsStable s → A.IsStable J → ∃ s', A.IsStable s' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLogRefinement A.F s s' ∧
    ∀ w ∈ A.F.tube A.space, A.IsDominatedAt s J w → Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsPrincipalAtCenter A.F s' J w

def StableIdealAndLocalizationProperties : Prop :=
  Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.StableUnderIdealOps κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.MonomialIdealStrictlyStable κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.StableIdealClosureProperties κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLocalization κ ∧
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizationProperties κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends κ ∧ ExistsStableLogRefinementPrincipalAtCenter κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableSncRefinement κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses κ

def RelativeResolutionWithStableIdealProperties : Prop := (∀ n, HasRelativeResolutionOfEffectiveDimLE κ n) ∧ StableIdealAndLocalizationProperties κ

def HasPointwiseSeeingAndReduction : Prop := ∀ n, HasPointwiseSeeingAndReductionOfDimLE κ n

def HasLogOrderEventuallyEqBound : Prop := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderEventuallyEqBound κ

def SeeingCenterAndLogBlowupProperties : Prop := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.SeeingProperties κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CenterAndPrincipalityProperties κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupProperties κ

def TiltSideProperties : Prop := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties κ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties κ

end

def ResolutionHypothesesOfCharP (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] : Prop :=
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  HasPointwiseSeeingAndReduction κ ∧ HasLogOrderEventuallyEqBound κ ∧ StableIdealAndLocalizationProperties κ ∧ RelativeResolutionWithStableIdealProperties κ ∧ SeeingCenterAndLogBlowupProperties κ ∧ TiltSideProperties κ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
