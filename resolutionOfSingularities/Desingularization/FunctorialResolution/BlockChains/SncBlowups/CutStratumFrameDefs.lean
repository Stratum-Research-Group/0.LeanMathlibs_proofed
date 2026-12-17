import Desingularization.SemistableReduction.SncBlowups.CutStratumFrameDefs
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSncModelDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.DeltaIdealStableGeneratedByMinors : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
  (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (c : ℕ) (y : Fin c → A.K), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ → Desingularization.LogRegularModels.IsCoherentIdeal A.space φ →
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → IsMinimalGeneratingSystem ξ y → (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R 0 c) →
  c'.IsStable F'.X (mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
    IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ResolutionFrameOfCutStratum : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
  (pp : IsPrincipalUniformizer F') (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c m s : ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ → Desingularization.LogRegularModels.IsCoherentIdeal A.space φ →
  (1 : A.K) ∈ φ ξ → (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → s < r + c → A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s →
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsIdealSeeingOnRegion ⟨K', A.j, F', c', pp⟩
end Desingularization.SemistableReduction.SingularLocusIdeals
