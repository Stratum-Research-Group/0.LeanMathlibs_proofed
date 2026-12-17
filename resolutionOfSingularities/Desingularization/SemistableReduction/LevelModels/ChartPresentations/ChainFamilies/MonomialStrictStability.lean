import Desingularization.SemistableReduction.SeriesFamilies.MonomialIdealStability
import Desingularization.SemistableReduction.SeriesFamilies.SpanInBasic
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLifts
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u

variable (k : Type u) [Field k]

theorem monomialStrictlyStable_of_chainFamilyProperties (hChF : ChainFamilyProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hKeep : CoeffPreservationProperties k) :
    SemistableCenters.PrincipalizingMonomialBlowup.MonomialStrictlyStable k := by
  intro K _ _ j F W c V J _ hW hVW hmono m hm R hR p hp f hf
  have hRW : R ∈ W := hVW.1 hR
  have hWv := hModel.var hW
  have hWW := isOpenIn_self hVar hWv.1
  have hmem : IsChainPresentation c R p := Or.inr ⟨m, hm, hp⟩
  have hpiF := (hChF.pi c hW hWW hWv.2.1).2 R hRW p hmem
  have hkeep := (hChF.mapsCoeffsInto_of_isMember c hWv.1 hWv.2.1 hRW hmem).1
  rw [hmono R hR] at hf ⊢
  refine hKeep.kspan p.τ hkeep ?_ f hf
  intro g hg
  obtain ⟨u, hu, -, hτ⟩ := hpiF.2 g hg.2
  intro d
  rw [hτ, MvPowerSeries.coeff_C_mul, mul_comm]
  exact mul_mem_spanIn (hu d) (subset_spanIn hg)

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLifts
