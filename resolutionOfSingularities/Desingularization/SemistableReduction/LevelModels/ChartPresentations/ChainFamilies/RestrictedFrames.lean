import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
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
import Desingularization.SemistableReduction.LevelModels.StableIdeals.VerticalResolutionIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ExistsRestrictedFrame : Prop := ∀ (A : UniformizerFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable A.c (closureIdeal ξ) → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsPrincipalStable A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) →
  ∃ F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j, IsPrincipalUniformizer F' ∧ F'.X = restrictSpace A.space ρ ∧ F'.π = restrictIdeal A.space ρ φ ∧
    ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : A.K) ∈ A.F.G.pc l ∧ ρ f = x

def RestrictionPreservesMonomialsAndUnits : Prop := ∀ (A : UniformizerFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r : ℕ), ξ ∈ A.space → A.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ → 0 < r → IsResidueMap ξ ρ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable A.c (closureIdeal ξ) → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsPrincipalStable A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → Desingularization.SemistableReduction.LevelSubrings.IsSncCut A.F.π A.ϖ ξ R r) → Desingularization.SemistableReduction.LevelSubrings.NoUnitRadiusOnZeroLocus A ξ φ →
  ∀ R' ∈ restrictSpace A.space ρ, ∀ R, LiesOverPoint A.space ρ R' R →
    (∀ a : ξ, (a : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R → ρ a ≠ 0 → ρ a ∈ Desingularization.LogRegularModels.monomials (restrictIdeal A.space ρ φ) R') ∧
    ∀ m ∈ A.c.M, ∀ q ∈ m.presAt R, ∀ t' q', Induces ξ ρ A.c.tor t' → Induces ξ ρ q q' → Desingularization.LogRegularModels.IsUnitIn R' q'.T →
      IsLogSubmersive (restrictIdeal A.space ρ φ) R' (composeList [t', q'])

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
