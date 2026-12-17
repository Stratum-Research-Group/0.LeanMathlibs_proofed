import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

def CodimLEOfRestriction : Prop := ∀ (A : LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c m : ℕ), SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ → IsPrincipalUniformizer F' →
  Desingularization.LogRegularModels.IsCoherentIdeal A.space φ → (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → (1 : A.K) ∈ φ ξ → A.CodimLE m →
  ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m

def CodimLEOfDominatingModel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j) (W V : Desingularization.LogRegularModels.Model k K) (c : PresentationChain F V)
    (c' : PresentationChain F' F'.X) (m : ℕ), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → F'.G = F.G → LiesOver F'.X V →
  IsEquivariant c F'.X → SamePresentations c c' → (∀ R ∈ F'.X, F'.π R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R)) →
  (∀ w ∈ F.tube V, c.CodimLE V w m) → ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m

def CubeCodimLE : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ m, A.CodimLE m → B.CodimLE m

def GoodLocusInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (W V : Desingularization.LogRegularModels.Model k K) (c : PresentationChain F V),
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByInvariantCharts V →
  (c.IsStable V (complementIdeal V {R ∈ V | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R}) ∧ IsStrictlyStable c V (complementIdeal V {R ∈ V | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R})) ∧
  (c.IsStable V (complementIdeal V {R ∈ V | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R}) ∧ IsStrictlyStable c V (complementIdeal V {R ∈ V | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R})) ∧
  F.G.IsCoveredByInvariantCharts {R ∈ V | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R}

def ExtendStrictlyStableIdeal : Prop := ∀ (A : LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K) (J : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space s) →
  V.Nonempty → IsStrictlyStable A.c V J → Desingularization.LogRegularModels.IsCosupportedIn V J A.uniformizerIdeal → ∃ (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable I ∧
    Desingularization.LogRegularModels.normalizedBlowup A.space I = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.extendByClosure V J) ∧ ∀ R ∈ V, Desingularization.LogRegularModels.pullback A.space I R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback A.space s) d) J R

def MonomialIsQuotientOfStable : Prop := ∀ (A : LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R,
  ∃ (I J : Desingularization.LogRegularModels.IdealSheaf k A.K) (b : A.K), A.IsStable I ∧ A.IsStable J ∧ b ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space I R = Desingularization.LogRegularModels.spanIn R {m * b} ∧ Desingularization.LogRegularModels.pullback A.space J R = Desingularization.LogRegularModels.spanIn R {b}

def ExistsStableSncRefinement : Prop := ∀ (A : LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → ∃ s', A.IsStable s' ∧ LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space s') (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
  (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s') ∧
  ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s', ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R' ∧ IsLogBlowupPoint A.uniformizerIdeal R R'

def ExistsHomogeneousLogCoord : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (A R : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A →
  Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits R ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} → S ⊆ A → (∀ f ∈ S, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) → (∃ f ∈ S, f ≠ 0) →
  π R = Desingularization.LogRegularModels.spanIn R S → ∀ c : Desingularization.LogRegularModels.LogCoordinates R (π R), ∃ c' : Desingularization.LogRegularModels.LogCoordinates R (π R), (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (c'.e i : K)) ∧ (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (c'.y i)) ∧
    (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (c'.W i)) ∧ ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q

end Desingularization.SemistableReduction.BallFamilies
