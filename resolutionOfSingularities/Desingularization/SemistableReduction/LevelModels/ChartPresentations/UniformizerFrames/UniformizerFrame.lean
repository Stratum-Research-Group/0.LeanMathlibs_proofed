import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.CubePatching.PointwiseModelSystem
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses MonomialIdealStrictlyStable IsStableUnderIdealOps
universe u

structure UniformizerFrame (k : Type u) [Field k] where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  j : ℕ
  F : Desingularization.LogRegularModels.TorusInvariantPair k K j
  c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X
  pp : IsPrincipalUniformizer F
  ϖ : K
  hπ : F.π = principalIdeal ϖ
  fixes_uniformizer : c.tor.τ ϖ = C ϖ ∧ ∀ m ∈ c.M, ∀ i, (m.p i).τ ϖ = C ϖ
  unitV : ∀ m ∈ c.M, ∀ R ∈ F.X, ϖ ∈ Desingularization.LogRegularModels.nonUnits R → ∀ q ∈ m.presAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
    Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R ϖ (composeList [c.tor, q])
attribute [instance] UniformizerFrame.instField UniformizerFrame.instAlgebra

variable {k : Type u} [Field k]
namespace UniformizerFrame
open Desingularization.SemistableReduction.Cubes.LocalizedFrame
variable (A : UniformizerFrame k)
abbrev space : Desingularization.LogRegularModels.Model k A.K := A.F.X
abbrev Point : Type u := Desingularization.LogRegularModels.SeminormPoint k A.K
abbrev piIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := Desingularization.LogRegularModels.pullback A.F.X A.F.π
abbrev IsStableIdeal (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.c.IsStable A.F.X J
noncomputable abbrev idealNorm (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : ℝ := Desingularization.LogRegularModels.idealNorm A.F.X J w
end UniformizerFrame

structure IsLocalizedFrame {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X)
    (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  st : c.IsStable F.X J
  op : Desingularization.LogRegularModels.IsOpenSubspace F'.X (Desingularization.LogRegularModels.normalizedBlowup F.X J)
  G_eq : F'.G = F.G
  π_eq : ∀ R ∈ F'.X, F'.π R = Desingularization.LogRegularModels.pullback F.X F.π R
  lifts : List.Forall₂ (fun (m : ChartFamily F.X) (m' : ChartFamily F'.X) => ∀ R ∈ F'.X, m'.presAt R = m.presAt R) c.M c'.M

end Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
