import Desingularization.SemistableReduction.SeriesFamilies.RestrictionUnitCondition
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictionAtCut
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators

namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability

open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem restrictionPreservesMonomialsAndUnits_of_restrictionAtCut (hBase : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdeal : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hCoeffSpan : CoeffSpanProperties k)
    (hKeep : CoeffPreservationProperties k) (hTor : HasTorusPresentations k) (hChF : ChainFamilyProperties k) (hIndF : ResidueMapInducedPresentationProperties k)
    (hCB : ConsequencesOfCut k) (hTS : StratumSncForTrace k) (hSncLogCoord : SncLogCoordProperties k) (hRB : NormalizedClosureProperties k) (hUV : Desingularization.SemistableReduction.LevelSubrings.LogSubmersiveRestrictionAtCut k) :
    RestrictionPreservesMonomialsAndUnits k := by
  intro A ξ K' _ _ ρ φ r hξ hvert hr hρ hS hφ h1 hcut1 hV2 R' hR' R hB
  refine ⟨fun a ha ha0 => RestrictionPreservesUnitCondition.apply_mem_monomials_restrictIdeal hBase hVar hCoherentIdeal hCB hRB A.F.var A.F.π φ A.F.idl hφ.1.1.1 hξ hρ
    (fun R hR hle hu => RestrictionPreservesMonomialsAndUnits.isCutOutByBoundary_of_isSncCut (hcut1 R hR hle hu)) hR' hB (hφ.2 R hB.1) a ha ha0, ?_⟩
  intro m hm q hq t' q' ht hq' hT
  exact RestrictionPreservesMonomialsAndUnits.logSubmersive_restrictIdeal_word_induced hBase hVar hCoherentIdeal hIcl hCoeffSpan hKeep hTor hChF hIndF hCB hTS hSncLogCoord hRB hUV
    A ξ K' ρ φ r hξ hvert hr hρ hS hφ h1 hcut1 hV2 R' hR' R hB m hm q hq t' q' ht hq' hT

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
