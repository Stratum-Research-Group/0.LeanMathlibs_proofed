import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.LogBlowupPoints
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame

open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def LocalizedFrameCompatibility : Prop := ∀ (A : UniformizerFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X),
  IsLocalizedFrame A.F F' A.c c' J →
  F'.tube F'.X = A.F.tube F'.X ∧ F'.tube F'.X ⊆ A.F.tube A.space ∧ F'.link = A.F.link ∩ F'.tube F'.X ∧
  (∀ R, BirationalAlgebra.IsLocalSubalgebra R → (∃ z ∈ F'.X, Desingularization.LogRegularModels.Dominates R z) → Desingularization.LogRegularModels.pullback F'.X F'.π R = A.piIdeal R ∧ ∀ I, Desingularization.LogRegularModels.pullback F'.X (Desingularization.LogRegularModels.pullback A.space I) R = Desingularization.LogRegularModels.pullback A.space I R) ∧
  (∀ I, A.F.IsAdmissibleIdeal A.space I → F'.IsAdmissibleIdeal F'.X (Desingularization.LogRegularModels.pullback A.space I) ∧ (A.IsStableIdeal I → c'.IsStable F'.X (Desingularization.LogRegularModels.pullback A.space I)) ∧
    ∀ w ∈ F'.tube F'.X, Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) w = A.idealNorm I w ∧
      ∀ R, _root_.Desingularization.SemistableReduction.Cubes.IsCenterOnNormalizedBlowup F' (Desingularization.LogRegularModels.pullback A.space I) w R ↔ _root_.Desingularization.SemistableReduction.Cubes.IsCenterOnNormalizedBlowup A.F (mulIdeal I J) w R) ∧
  ∀ I', c'.IsStable F'.X I' → ∃ (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStableIdeal I ∧ ∀ w ∈ F'.tube F'.X,
    A.idealNorm I w = A.idealNorm J w ^ d * Desingularization.LogRegularModels.idealNorm F'.X I' w ∧ ∀ R, _root_.Desingularization.SemistableReduction.Cubes.IsCenterOnNormalizedBlowup F' I' w R ↔ _root_.Desingularization.SemistableReduction.Cubes.IsCenterOnNormalizedBlowup A.F I w R

end Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
