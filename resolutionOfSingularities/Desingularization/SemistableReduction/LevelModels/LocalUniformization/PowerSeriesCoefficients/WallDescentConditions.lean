import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def HasWeight (i : K →ₐ[k] K') (μ : K') (l : ℤ) (f : K') : Prop := ∃ g, f = i g * μ ^ l

def IsWeightHomogeneous (i : K →ₐ[k] K') (μ : K') (f : K') : Prop := ∃ l, HasWeight i μ l f

def IsWeightInvariant (i : K →ₐ[k] K') (μ : K') (A : Subalgebra vk.integer K') : Prop :=
  ∀ f ∈ A, f ∈ Submodule.span vk.integer {g | g ∈ A ∧ IsWeightHomogeneous i μ g}
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def wall (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K) : ModelSpace vk B.K :=
  {R' | R' ∈ normalizedBlowup B.variety Ξ ∧ IsPrincipalWithUnitRatio i A.variety μ M a b R'}
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExistsGradingByPowers : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeInOneVariable A B i μ N →
  ∃ G : TorusGrading vk B.K 1, (∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x}) ∧
    ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasWeight i μ e x

def WallIsOpenInvariant : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ →
  IsOpenSubspace (wall A B i μ M a b Ξ) (normalizedBlowup B.variety Ξ) ∧ B.F.G.IsCoveredByHomogeneousCharts (wall A B i μ M a b Ξ)

def TorusIdealStrictlyStableOnWall : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ →
  IsStrictlyStable B.c (wall A B i μ M a b Ξ) (torificIdeal i μ M) ∧
  IsStrictlyStable B.c (wall A B i μ M a b Ξ) (idealMul (pullback B.variety Ξ) (torificIdeal i μ M)) ∧
  IsCosupportedIn (wall A B i μ M a b Ξ) (torificIdeal i μ M) B.boundaryIdeal ∧
  IsCosupportedIn (wall A B i μ M a b Ξ) (idealMul (pullback B.variety Ξ) (torificIdeal i μ M)) B.boundaryIdeal

def PullbackPrincipalOnWall : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → ∀ R' ∈ wall A B i μ M a b Ξ,
  ∃ f g : A.K, f ≠ 0 ∧ g ≠ 0 ∧ pullbackIdeal i A.variety a R' = span R' {i f} ∧ pullbackIdeal i A.variety b R' = span R' {i g} ∧
    IsUnitIn R' (μ ^ M * i g / i f) ∧
    pullback A.variety a (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) {f} ∧ pullback A.variety b (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) {g}

def InvariantChartComapIsChart : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
  (E : Subalgebra vk.integer K') (M : ℕ) (c : K),
  Transcendental i.fieldRange μ → IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ → 0 < M →
  GlobalPrincipalization.IsAffineChart E → IsWeightInvariant i μ E → IsUnitIn E (μ ^ M * i c) →
  GlobalPrincipalization.IsAffineChart (E.comap (i.restrictScalars vk.integer)) ∧
  (∀ l : ℤ, ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasWeight i μ l f) ∧
    ∀ R' ∈ spec E, span R' {f | f ∈ R' ∧ HasWeight i μ l f} = span R' S) ∧
  (∀ R' ∈ spec E, R'.comap (i.restrictScalars vk.integer) ∈ spec (E.comap (i.restrictScalars vk.integer))) ∧
  ∀ C : Subalgebra vk.integer K,
    (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap (i.restrictScalars vk.integer) = GlobalPrincipalization.normalization C
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
