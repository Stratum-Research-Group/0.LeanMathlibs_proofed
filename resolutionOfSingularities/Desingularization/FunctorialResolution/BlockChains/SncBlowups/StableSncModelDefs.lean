import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.BallFamilies
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ F.X, ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt R) → PreservesCoeffs p.τ (J R)

structure _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X) {ξ : Subalgebra k K}
    (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  mem : ξ ∈ F.X
  res : IsResidueMap ξ ρ
  X_eq : F'.X = restrictSpace F.X ρ
  π_eq : ∀ R' ∈ F'.X, F'.π R' = restrictIdeal F.X ρ φ R'
  pc : ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : K) ∈ F.G.pc l ∧ ρ f = x
  tor : Induces ξ ρ c.tor c'.tor
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R' ∈ F'.X, ∀ R, LiesOverPoint F.X ρ R' R →
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, Induces ξ ρ p p') ∧ ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', Induces ξ ρ p p') c.M c'.M

end
section
variable {k : Type u} [Field k]

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F') : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.IsStable J ∧ ∀ R ∈ A.space, IsPrincipalAt J R

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Prop := ∀ R ∈ A.space, ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R

structure _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumHypotheses (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop where
  mem : ξ ∈ A.space
  ne : ξ ≠ ⊤
  inv : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)
  phi : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A φ
  unit : (1 : A.K) ∈ φ ξ
  sig : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A σ
  le : ∀ R ∈ A.space, φ R ⊆ σ R
  E_st : ∀ i, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A (E i)
  cut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → CutWithBoundaryIdeals A.F.π ξ R E c
  rc : c = 0 ∨ r = 0
  snc : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R ∧ c = 0
  usnc : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit A
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit A →
  ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X), IsPrincipalUniformizer F' ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k),
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J → A.IsStable J) ∧
  (∀ J, A.IsStable J → A.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (radicalIdeal J)) ∧ (∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A J → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c oneIdeal ∧
  (∀ I J, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c I → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (mulIdeal I J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (addIdeal I J) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (powIdeal I n)) ∧
  (∀ r (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K), (∀ i, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (E i)) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (sumIdeal E)) ∧
  (∀ ξ ∈ A.space, (∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ)) → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, ∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J → J ξ ⊆ ξ → Desingularization.LogRegularModels.radical ξ (J ξ) = Desingularization.LogRegularModels.nonUnits ξ → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)) ∧
  (∀ ξ ∈ A.space, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → (1 : A.K) ∉ A.F.π ξ → A.IsStable (closureIdeal ξ)) ∧
  ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J → A.F.G.IsInvariantIdeal A.space J ∧ ∀ M, A.IsStable (addIdeal J (powIdeal A.F.π M))

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
  (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ → A.IsStable φ → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) →
  (∀ σ, A.IsStable σ → (∀ R ∈ A.space, φ R ⊆ Desingularization.LogRegularModels.radical R (σ R)) → c'.IsStable F'.X (restrictIdeal A.space ρ σ)) ∧
  ∀ J', c'.IsStable F'.X J' → A.IsStable (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J')) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J')) ∧
    ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J') R ∧ φ R ⊆ Desingularization.LogRegularModels.radical R (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J') R)

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel : Prop := ∀ (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J σ : Desingularization.LogRegularModels.IdealSheaf k B.K), B.ExistsIdealSeeingOnRegion → B.IsStable J → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal B σ →
  (∀ R ∈ B.space, (1 : B.K) ∉ σ R → Desingularization.LogRegularModels.IsLogRegular B.F.π R ∧ IsPrincipalAt J R) →
  ∃ a, B.IsStable a ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.uniformizerIdeal R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J) R) ∧
    ∀ R ∈ B.space, σ R ⊆ B.F.π R → Desingularization.LogRegularModels.IsMonomialIdeal B.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (r c m s : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumHypotheses A ξ r c E φ σ → s < r + c → A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s →
  ∃ J, A.IsStable J ∧ (∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J R) ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R) ∧
    ∀ R ∈ A.space, σ R ⊆ φ R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R
end Desingularization.SemistableReduction.SingularLocusIdeals
