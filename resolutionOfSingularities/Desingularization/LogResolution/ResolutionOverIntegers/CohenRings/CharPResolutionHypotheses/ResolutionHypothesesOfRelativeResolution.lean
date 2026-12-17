import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RelativeResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogOrderReductionBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses

open Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties

section
variable (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ]

theorem logOrderEventuallyEqBound : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogOrderEventuallyEqBound κ := (orderCalculus κ).bound

theorem seeingProperties : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.SeeingProperties κ := (orderCalculus κ).see

theorem centerProperties : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CenterAndPrincipalityProperties κ := (orderCalculus κ).cn

theorem logBlowupProperties : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupProperties κ := (orderCalculus κ).lb

theorem hasLogOrderEventuallyEqBound : HasLogOrderEventuallyEqBound κ := logOrderEventuallyEqBound κ

theorem seeingCenterLogBlowupProperties : SeeingCenterAndLogBlowupProperties κ := ⟨seeingProperties κ, centerProperties κ, logBlowupProperties κ⟩

theorem stableIdealAndLocalization : StableIdealAndLocalizationProperties κ :=
  ⟨stableUnderIdealOps κ, monomialIdealStrictlyStable κ, stableIdealClosureProperties κ, existsLocalization κ, localizationProperties κ,
    strictStableIdealExtends κ, (orderCalculus κ).see.step, stableSncRefinement κ, localResolutionHypotheses κ⟩

theorem tiltSideProperties : TiltSideProperties κ := ⟨gaussPointExistsUnique κ, modelProperties κ, chainProperties κ, subalgebraSpecProperties κ⟩

theorem hasPointwiseSeeingAndReduction_of_hasRelativeResolution (hRelativeResolution : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE κ n) : HasPointwiseSeeingAndReduction κ := by
  intro n A hA
  have hAll : ∀ B : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame κ, B.effectiveDim = A.effectiveDim → B.HasRelativeResolution := fun B hBn => hRelativeResolution n B (hBn.le.trans hA)
  exact ⟨pointwiseRelativeSeeingOfUniform κ A (A.effectiveDim + A.rank) (hasCodimLEEffectiveDimAddRank κ A) (fun B hBn _ => hAll B hBn), fun ν =>
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PointwiseLogOrderReduction.pointwiseLogOrderReductionAt_of_lower (orderCalculus κ) (familyProperties κ) (pointwiseLogOrderReductionSucc κ) ν A (A.effectiveDim + A.rank) (hasCodimLEEffectiveDimAddRank κ A)
      (fun B _ hBn _ _ => hAll B hBn)⟩

theorem hasRelativeResolutionOfEffectiveDimLE_of_charts_toric_rankSucc (hChartsAlongAxes : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartsAlongAxesAfterGaussExtension κ n) (hT : Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement κ) (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution κ) :
    ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE κ n := fun n => hasRelativeResolutionOfEffectiveDimLE_of_toricRefinement κ n (hChartsAlongAxes n) hT hR

theorem hasRelativeResolutionWithLocalConditions_of_hasRelativeResolution (hRelativeResolution : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE κ n) : RelativeResolutionWithStableIdealProperties κ := ⟨hRelativeResolution, stableIdealAndLocalization κ⟩

theorem resolutionHypotheses_of_hasRelativeResolution (hRelativeResolution : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE κ n) :
    HasPointwiseSeeingAndReduction κ ∧ HasLogOrderEventuallyEqBound κ ∧ StableIdealAndLocalizationProperties κ ∧ RelativeResolutionWithStableIdealProperties κ ∧ SeeingCenterAndLogBlowupProperties κ ∧ TiltSideProperties κ :=
  ⟨hasPointwiseSeeingAndReduction_of_hasRelativeResolution κ hRelativeResolution, hasLogOrderEventuallyEqBound κ, stableIdealAndLocalization κ, hasRelativeResolutionWithLocalConditions_of_hasRelativeResolution κ hRelativeResolution, seeingCenterLogBlowupProperties κ, tiltSideProperties κ⟩

end

theorem resolutionHypothesesOfCharP_of_charts_toric_rankSucc (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
    (hChartsAlongAxes : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p; ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartsAlongAxesAfterGaussExtension κ n)
    (hT : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p; Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement κ)
    (hR : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p; Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution κ) : ResolutionHypothesesOfCharP p κ := by
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  exact resolutionHypotheses_of_hasRelativeResolution κ (hasRelativeResolutionOfEffectiveDimLE_of_charts_toric_rankSucc κ hChartsAlongAxes hT hR)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses
