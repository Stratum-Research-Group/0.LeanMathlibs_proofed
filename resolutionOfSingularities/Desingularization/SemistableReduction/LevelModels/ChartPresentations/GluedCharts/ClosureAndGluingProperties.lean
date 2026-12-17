import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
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
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def MonomialIdealProperties : Prop := ∀ (A : UniformizerFrame k),
  (∀ V J, Desingularization.LogRegularModels.IsOpenSubspace V A.space → A.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular A.F.π R) → A.F.IsAdmissibleIdeal V J →
    (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) → ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) R) ∧
  (∀ V V₀ J, Desingularization.LogRegularModels.IsOpenSubspace V A.space → A.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular A.F.π R) → Desingularization.LogRegularModels.IsOpenSubspace V₀ V → A.F.G.IsCoveredByInvariantCharts V₀ →
    V₀.Nonempty → A.F.IsAdmissibleIdeal V₀ J → (∀ R ∈ V₀, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) → ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.LogRegularModels.extendByClosure V₀ J) R) ∧
  (∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ R ∈ A.space, Desingularization.LogRegularModels.IsLogRegular A.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) R ∧
    ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.piIdeal R') ∧
  (∀ R ∈ A.space, ∀ I J, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π I R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (mulIdeal I J) R ∧
    Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (addIdeal I J) R ∧ ∀ n, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (powIdeal I n) R) ∧
  (∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ R ∈ A.space, IsPrincipalAt J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) ∧
  ∀ R ∈ A.space, (1 : A.K) ∈ A.F.π R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R
def GoodNearSigma : Prop := ∀ (A : UniformizerFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K'),
  ClosureSncHypotheses A ξ r c E φ σ → IsRestriction A.F F' A.c c' ρ φ →
  (∀ R' ∈ F'.X, IsPrincipalAt (restrictIdeal A.space ρ σ) R' ∧ ((1 : K') ∉ restrictIdeal A.space ρ σ R' → Desingularization.LogRegularModels.IsLogRegular F'.π R' ∧ c = 0)) ∧
  ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∉ σ R → residueImage ρ R ∈ F'.X ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ) R ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (sumIdeal E) R ∧
    (σ R ⊆ φ R → restrictIdeal A.space ρ σ (residueImage ρ R) ⊆ F'.π (residueImage ρ R)) ∧
    ∀ J', Desingularization.LogRegularModels.IsCoherentIdeal F'.X J' → Desingularization.LogRegularModels.IsMonomialIdeal F'.π J' (residueImage ρ R) → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (preimageIdeal A.space ρ J') R
def GluedChartSnc : Prop := ∀ (A : UniformizerFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K') (a : Desingularization.LogRegularModels.IdealSheaf k K'),
  ClosureSncHypotheses A ξ r c E φ σ → IsRestriction A.F F' A.c c' ρ φ → F'.IsAdmissibleIdeal F'.X a → (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T) →
  (c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y)) T) ∧
    Desingularization.LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
    IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) →
  ∃ s d e : ℕ, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (weightedBlowupIdeal (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e)),
    R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.piIdeal R
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
