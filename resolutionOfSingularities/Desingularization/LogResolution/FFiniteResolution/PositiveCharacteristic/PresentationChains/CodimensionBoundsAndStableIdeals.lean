import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

def CodimLEOnRestriction : Prop := ∀ (A : LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K) (r c m : ℕ), GaussPointCharts.IsRestrictionToClosure A.F F' A.c c' ρ φ → BoundaryIdealPrincipal F' →
  IsCoherentIdeal A.space φ → (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → (1 : A.K) ∈ φ ξ → A.HasCodimLE m →
  ∀ w ∈ F'.tube F'.X, c'.HasCodimLE F'.X w m

def CodimLEOnModel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F F' : TorusVarietyWithBoundary k K j) (W V : BirationalSpace k K) (c : PresentationChain F V)
    (c' : PresentationChain F' F'.X) (m : ℕ), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → F'.G = F.G → LiesOver F'.X V →
  IsEquivariant c F'.X → SameFamiliesAt c c' → (∀ R ∈ F'.X, F'.π R ⊆ radicalIn R (pullback F.X F.π R)) →
  (∀ w ∈ F.tube V, c.HasCodimLE V w m) → ∀ w ∈ F'.tube F'.X, c'.HasCodimLE F'.X w m

def CodimLEOnCube : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ m, A.HasCodimLE m → B.HasCodimLE m

def GoodSncLocusInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : TorusVarietyWithBoundary k K j) (W V : BirationalSpace k K) (c : PresentationChain F V),
  F.IsNormalizedBlowup W → IsOpenIn V W → V.Nonempty → F.G.IsCoveredByGradedCharts V →
  (c.IsStableIdeal V (complementIdeal V {R ∈ V | IsLogRegular (pullback F.X F.π) R}) ∧ IsStrictlyStable c V (complementIdeal V {R ∈ V | IsLogRegular (pullback F.X F.π) R})) ∧
  (c.IsStableIdeal V (complementIdeal V {R ∈ V | IsSimpleNormalCrossingsAt (pullback F.X F.π) R}) ∧ IsStrictlyStable c V (complementIdeal V {R ∈ V | IsSimpleNormalCrossingsAt (pullback F.X F.π) R})) ∧
  F.G.IsCoveredByGradedCharts {R ∈ V | IsSimpleNormalCrossingsAt (pullback F.X F.π) R}

def StrictStableIdealExtends : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K) (V : BirationalSpace k A.K) (J : IdealSheaf k A.K), A.IsStable s → IsOpenIn V (normalizedBlowup A.space s) →
  V.Nonempty → IsStrictlyStable A.c V J → IsCosupportedIn V J A.boundaryIdeal → ∃ (I : IdealSheaf k A.K) (d : ℕ), A.IsStable I ∧
    normalizedBlowup A.space I = normalizedBlowup (normalizedBlowup A.space s) (extendFromOpen V J) ∧ ∀ R ∈ V, pullback A.space I R = mulIdeal (powIdeal (pullback A.space s) d) J R

def MonomialIsQuotientOfStable : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K), A.IsStable s → ∀ R ∈ normalizedBlowup A.space s, ∀ m ∈ monomials A.boundaryIdeal R,
  ∃ (I J : IdealSheaf k A.K) (b : A.K), A.IsStable I ∧ A.IsStable J ∧ b ≠ 0 ∧ pullback A.space I R = spanIn R {m * b} ∧ pullback A.space J R = spanIn R {b}

def StableSncRefinement : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K), A.IsStable s → ∃ s', A.IsStable s' ∧ LiesOver (normalizedBlowup A.space s') (normalizedBlowup A.space s) ∧
  (∀ R ∈ normalizedBlowup A.space s, IsSimpleNormalCrossingsAt A.boundaryIdeal R → R ∈ normalizedBlowup A.space s') ∧
  ∀ R' ∈ normalizedBlowup A.space s', ∀ R ∈ normalizedBlowup A.space s, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R' ∧ IsLogBlowupPoint A.boundaryIdeal R R'

def ExistsHomogeneousLogCoord : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : TorusGrading k K j) (π : IdealSheaf k K)
    (A R : Subalgebra k K) (S : Set K), GlobalPresentations.IsAffineChart A → G.IsGradedSubalgebra A → R ∈ spec A →
  nonUnitsIn R = spanIn R {f | f ∈ A ∧ f ∈ nonUnitsIn R ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f} → S ⊆ A → (∀ f ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) → (∃ f ∈ S, f ≠ 0) →
  π R = spanIn R S → ∀ c : LogCoordinates R (π R), ∃ c' : LogCoordinates R (π R), (∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (c'.e i : K)) ∧ (∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (c'.y i)) ∧
    (∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (c'.W i)) ∧ ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
