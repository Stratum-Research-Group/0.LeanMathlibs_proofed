import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
namespace Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.GermFamilies
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
universe u
variable (k : Type u) [Field k]
def MonomialStrictlyStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F W) V J,
  IsPrincipalUniformizer F → F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) → ∀ m ∈ c.M, m.IsStrictlyStable V J
def NormalizedBlowupCompOfStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) J
  (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup F.X J)) J', c.IsStable F.X J →
  List.Forall₂ (fun (m : ChartFamily F.X) (m' : ChartFamily (Desingularization.LogRegularModels.normalizedBlowup F.X J)) => ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, m'.presAt R ⊆ m.presAt R) c.M c'.M →
  c'.IsStable (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' → ∃ (J'' : Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ), c.IsStable F.X J'' ∧ Desingularization.LogRegularModels.normalizedBlowup F.X J'' = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' ∧
    ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.pullback F.X J'' R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) d) J' R
def StableUnderAddMulPow : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X),
  c.IsStable F.X F.π ∧ ∀ I J, c.IsStable F.X I → c.IsStable F.X J →
    c.IsStable F.X (addIdeal I J) ∧ c.IsStable F.X (mulIdeal I J) ∧ ∀ n, c.IsStable F.X (powIdeal I n)
structure SemistableReductionHypotheses : Prop where
  nv : NormalizedBlowupIsVariety k
  cu : ClosureExtendsIdeal k
  go : GoodLocusIsOpen k
  mm : TaylorCoeffIdealMonomial k
  sb : StableIntegralClosureAndExtension k
  cl : ChainLiftsToNormalizedBlowup k
  nn : NormalizedBlowupIntegrallyClosed k
  ov : IsVarietyOfIsOpen k
  ii : InvSpaceInter k
  sm : IsModelSelf k
  ll : LogBlowupLocalProperties k
  ms : MonomialIdealBoundsTaylor k
  see : ValuationLeOfGaussNormTaylorCoeffLe k
  mst : MonomialStrictlyStable k
  bb : NormalizedBlowupCompOfStable k
  so : StableUnderAddMulPow k
  pp : ExistsPowIdealLe k
  np : ExistsMemIdealValuationPos k
  pq : PullbackIsQuasiCoherent k
end Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
