import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.FunctorialResolution.BlockChains.Patching.SncChartsAndGluing
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
end
variable (k : Type u) [Field k]
def _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.MonomialIdealStrictlyStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F W) V J,
  IsPrincipalUniformizer F → F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) → ∀ m ∈ c.M, m.IsStrictlyStable V J
def _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.BlowupCompositionStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) J
  (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup F.X J)) J', c.IsStable F.X J →
  List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (Desingularization.LogRegularModels.normalizedBlowup F.X J)) => ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M →
  c'.IsStable (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' → ∃ (J'' : Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ), c.IsStable F.X J'' ∧ Desingularization.LogRegularModels.normalizedBlowup F.X J'' = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' ∧
    ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.pullback F.X J'' R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) d) J' R
def _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X),
  c.IsStable F.X F.π ∧ ∀ I J, c.IsStable F.X I → c.IsStable F.X J →
    c.IsStable F.X (addIdeal I J) ∧ c.IsStable F.X (mulIdeal I J) ∧ ∀ n, c.IsStable F.X (powIdeal I n)
structure _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses : Prop where
  nv : NormalizedBlowupIsVariety k
  cu : ClosureExtendsIdeal k
  go : GoodLocusIsOpen k
  mm : TaylorCoeffIdealMonomial k
  sb : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k
  cl : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.ChainLiftsToBlowup k
  nn : NormalizedBlowupIntegrallyClosed k
  ov : IsVarietyOfIsOpen k
  ii : InvSpaceInter k
  sm : IsModelSelf k
  ll : LogBlowupLocalProperties k
  ms : MonomialIdealBoundsTaylor k
  see : ValuationLeOfGaussNormTaylorCoeffLe k
  mst : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.MonomialIdealStrictlyStable k
  bb : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.BlowupCompositionStable k
  so : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k
  pp : ExistsPowIdealLe k
  np : ExistsMemIdealValuationPos k
  pq : PullbackIsQuasiCoherent k
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
