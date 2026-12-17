import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → (∀ f (S : AddSubgroup A.K), HasCoeffsIn S (A.c.tor.τ f) → HasCoeffsIn (i '' S) (B.c.tor.τ (i f))) ∧
  (∀ (R : Subalgebra k A.K) m, MapsToUnitMultiple R A.c.tor.τ m → MapsToUnitMultiple (R.map i) B.c.tor.τ (i m)) ∧
  ∃ s : ι → Fin B.c.tor.N, Function.Injective s ∧ ∀ a, B.c.tor.τ (v a) = C (v a) * (1 + X (s a))
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallsPreservePoints : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V C c J', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.space, Desingularization.LogRegularModels.Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.SemistableReduction.BallPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  ∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → PreservesCoeffs p.τ z
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V C c J', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → PreservesCoeffs p.τ z) →
  ∃ m : PresentationFamily C.X, (∀ l, (m.p l).T = T) ∧ ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p ∧
    ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k A.K σ)
      (e : Fin p.N ≃ σ), IsLogCoordSystem A.uniformizerIdeal y x ε τ₀ ∧ IsBallTranslation i x ε T p e
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s J : Desingularization.LogRegularModels.IdealSheaf k A.K) (n : ℕ), A.IsStable s → A.IsStable J → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c A.space J →
  ∃ (D : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable D ∧
  ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w → A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s J n w

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) →
  ∃ F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j, IsPrincipalUniformizer F' ∧ F'.X = restrictSpace A.space ρ ∧ F'.π = restrictIdeal A.space ρ φ ∧
    ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : A.K) ∈ A.F.G.pc l ∧ ρ f = x
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionPreservesUnitCondition : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit A →
  ∀ R' ∈ restrictSpace A.space ρ, ∀ R, LiesOverPoint A.space ρ R' R →
    (∀ a : ξ, (a : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R → ρ a ≠ 0 → ρ a ∈ Desingularization.LogRegularModels.monomials (restrictIdeal A.space ρ φ) R') ∧
    ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, ∀ t' q', Induces ξ ρ A.c.tor t' → Induces ξ ρ q q' → Desingularization.LogRegularModels.IsUnitIn R' q'.T →
      IsLogSubmersive (restrictIdeal A.space ρ φ) R' (composeList [t', q'])
end Desingularization.SemistableReduction.BallFamilies
