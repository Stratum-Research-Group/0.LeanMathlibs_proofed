import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def HasMuWeight (i : K →ₐ[k] K') (μ : K') (l : ℤ) (f : K') : Prop := ∃ g, f = i g * μ ^ l

def IsMuHomogeneous (i : K →ₐ[k] K') (μ : K') (f : K') : Prop := ∃ l, HasMuWeight i μ l f

def IsMuInvariant (i : K →ₐ[k] K') (μ : K') (A : Subalgebra k K') : Prop :=
  ∀ f ∈ A, f ∈ Submodule.span k {g | g ∈ A ∧ IsMuHomogeneous i μ g}
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def wall (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.Model k B.K :=
  {R' | R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ ∧ IsOnWall i A.space μ M a b R'}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ExistsMuPowerGrading : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsOneVariableCube A B i μ N →
  ∃ G : Desingularization.LogRegularModels.TorusGrading k B.K 1, (∀ l, (G.pc l : Set B.K) = {x | HasMuWeight i μ (l 0) x}) ∧
    ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasMuWeight i μ e x

def WallIsInvariantOpen : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  Desingularization.LogRegularModels.IsOpenSubspace (wall A B i μ M a b Ξ) (Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) ∧ B.F.G.IsCoveredByInvariantCharts (wall A B i μ M a b Ξ)

def TorusIdealStrictlyStableOnWall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  IsStrictlyStable B.c (wall A B i μ M a b Ξ) (torificIdeal i μ M) ∧
  IsStrictlyStable B.c (wall A B i μ M a b Ξ) (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) ∧
  Desingularization.LogRegularModels.IsCosupportedIn (wall A B i μ M a b Ξ) (torificIdeal i μ M) B.uniformizerIdeal ∧
  Desingularization.LogRegularModels.IsCosupportedIn (wall A B i μ M a b Ξ) (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) B.uniformizerIdeal

def WallIdealsPrincipal : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ wall A B i μ M a b Ξ,
  ∃ f g : A.K, f ≠ 0 ∧ g ≠ 0 ∧ pullAlong i A.space a R' = Desingularization.LogRegularModels.spanIn R' {i f} ∧ pullAlong i A.space b R' = Desingularization.LogRegularModels.spanIn R' {i g} ∧
    Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i g / i f) ∧
    Desingularization.LogRegularModels.pullback A.space a (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) {f} ∧ Desingularization.LogRegularModels.pullback A.space b (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) {g}

def MuInvariantChartDescends : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
  (E : Subalgebra k K') (M : ℕ) (c : K),
  Transcendental i.fieldRange μ → IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ → 0 < M →
  Desingularization.LogRegularModels.IsAffineChart E → IsMuInvariant i μ E → Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c) →
  Desingularization.LogRegularModels.IsAffineChart (E.comap i) ∧
  (∀ l : ℤ, ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasMuWeight i μ l f) ∧
    ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.spanIn R' {f | f ∈ R' ∧ HasMuWeight i μ l f} = Desingularization.LogRegularModels.spanIn R' S) ∧
  (∀ R' ∈ Desingularization.LogRegularModels.spec E, R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i)) ∧
  ∀ C : Subalgebra k K,
    (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap i = Desingularization.LogRegularModels.normalization C
end Desingularization.SemistableReduction.BallFamilies
