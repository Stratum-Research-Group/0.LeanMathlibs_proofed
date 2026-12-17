import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CodimBoundOfResidue : Prop := ∀ (A : LocalizedFrame vk) (K' : Type u) [Field K'] [Algebra k K'] (F' : EquivariantVarietyWithBoundary vk K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra vk.integer A.K) (ρ : ξ →ₐ[vk.integer] K') (φ : IdealSheaf vk A.K) (r c m : ℕ), SemistableBlowups.IsClosureRestriction A.F F' A.c c' ρ φ → BoundaryIdealIsPrincipal F' →
  IsCoherentIdealSheaf A.variety φ → (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ φ R → ClosureCutOutByCoordinates A.F.π ξ R r c) → (1 : A.K) ∈ φ ξ → A.CodimLE m →
  ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m

def CodimBoundOfLift : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F F' : EquivariantVarietyWithBoundary vk K j) (W V : ModelSpace vk K) (c : PresentationChain F V)
    (c' : PresentationChain F' F'.X) (m : ℕ), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → F'.G = F.G → IsOver F'.X V →
  IsEquivariant c F'.X → SamePresentations c c' → (∀ R ∈ F'.X, F'.π R ⊆ radical R (pullback F.X F.π R)) →
  (∀ w ∈ F.tube V, c.CodimLE V w m) → ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m

def CodimBoundOfCube : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ m, A.CodimLE m → B.CodimLE m

def GoodLocusInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : EquivariantVarietyWithBoundary vk K j) (W V : ModelSpace vk K) (c : PresentationChain F V),
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByHomogeneousCharts V →
  (∃ J, c.IsStableIdeal V J ∧ IsStrictlyStable c V J ∧ ∀ R ∈ V, radical R (J R) = complementIdeal V {R ∈ V | HasLogCoordinates (pullback F.X F.π) R} R) ∧
  (∃ J, c.IsStableIdeal V J ∧ IsStrictlyStable c V J ∧ ∀ R ∈ V, radical R (J R) = complementIdeal V {R ∈ V | IsSemistableAt (pullback F.X F.π) R} R) ∧
  F.G.IsCoveredByHomogeneousCharts {R ∈ V | IsSemistableAt (pullback F.X F.π) R}

def StrictlyStableIdealExtends : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (V : ModelSpace vk A.K) (J : IdealSheaf vk A.K), A.IsStableIdeal s → IsOpenSubspace V (normalizedBlowup A.variety s) →
  V.Nonempty → IsStrictlyStable A.c V J → IsCosupportedIn V J A.boundaryIdeal → ∃ (I : IdealSheaf vk A.K) (d : ℕ), A.IsStableIdeal I ∧
    normalizedBlowup A.variety I = normalizedBlowup (normalizedBlowup A.variety s) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) ∧ ∀ R ∈ V, pullback A.variety I R = idealMul (idealPow (pullback A.variety s) d) J R

def MonomialIsQuotientOfStableIdeals : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K), A.IsStableIdeal s → ∀ R ∈ normalizedBlowup A.variety s, ∀ m ∈ monomials A.boundaryIdeal R,
  ∃ (I J : IdealSheaf vk A.K) (b : A.K), A.IsStableIdeal I ∧ A.IsStableIdeal J ∧ b ≠ 0 ∧ pullback A.variety I R = span R {m * b} ∧ pullback A.variety J R = span R {b}

def ExistsStableSncRefinement : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K), A.IsStableIdeal s → ∃ s', A.IsStableIdeal s' ∧ IsOver (normalizedBlowup A.variety s') (normalizedBlowup A.variety s) ∧
  ∀ R' ∈ normalizedBlowup A.variety s', ∀ R ∈ normalizedBlowup A.variety s, Dominates R' R → HasLogCoordinates A.boundaryIdeal R → IsSemistableAt A.boundaryIdeal R' ∧ IsPointOfLogBlowup A.boundaryIdeal R R'

def ExistsHomogeneousLogCoord : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : TorusGrading vk K j) (π : IdealSheaf vk K)
    (A R : Subalgebra vk.integer K) (S : Set K), GlobalPrincipalization.IsAffineChart A → G.IsHomogeneousSubalgebra A → R ∈ spec A →
  nonunitsIn R = span R {f | f ∈ A ∧ f ∈ nonunitsIn R ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} → S ⊆ A → (∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) → (∃ f ∈ S, f ≠ 0) →
  π R = span R S → ∀ c : LogCoordinates R (π R), ∃ c' : LogCoordinates R (π R), (∀ i, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (c'.e i : K)) ∧ (∀ i, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (c'.y i)) ∧
    (∀ i, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (c'.W i)) ∧ ∃ h : c'.r = c.r,
    ∀ q : k × (Fin c'.r → ℤ), q ∈ c'.monoid ↔ (q.1, fun i => q.2 (Fin.cast h.symm i)) ∈ c.monoid
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
