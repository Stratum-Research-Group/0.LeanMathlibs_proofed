import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def HasWeight (i : K →ₐ[k] K') (μ : K') (l : ℤ) (f : K') : Prop := ∃ g, f = i g * μ ^ l
def IsWeightHomogeneous (i : K →ₐ[k] K') (μ : K') (f : K') : Prop := ∃ l, HasWeight i μ l f
def IsWeightInvariant (i : K →ₐ[k] K') (μ : K') (A : Subalgebra k K') : Prop :=
  ∀ f ∈ A, f ∈ Submodule.span k {g | g ∈ A ∧ IsWeightHomogeneous i μ g}
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def wall (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K) : BirationalSpace k B.K :=
  {R' | R' ∈ normalizedBlowup B.space Ξ ∧ IsOnWall i A.space μ M a b R'}
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def WeightGradingExists : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeOneVariable A B i μ N →
  ∃ G : TorusGrading k B.K 1, (∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x}) ∧
    ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasWeight i μ e x

def WallIsOpenInvariant : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  IsOpenIn (wall A B i μ M a b Ξ) (normalizedBlowup B.space Ξ) ∧ B.F.G.IsCoveredByGradedCharts (wall A B i μ M a b Ξ)

def TorusIdealStableOnWall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  IsStrictlyStable B.c (wall A B i μ M a b Ξ) (torificIdeal i μ M) ∧
  IsStrictlyStable B.c (wall A B i μ M a b Ξ) (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M)) ∧
  IsCosupportedIn (wall A B i μ M a b Ξ) (torificIdeal i μ M) B.boundaryIdeal ∧
  IsCosupportedIn (wall A B i μ M a b Ξ) (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M)) B.boundaryIdeal

def WallIdealsPrincipal : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ wall A B i μ M a b Ξ,
  ∃ f g : A.K, f ≠ 0 ∧ g ≠ 0 ∧ pullbackIdeal i A.space a R' = spanIn R' {i f} ∧ pullbackIdeal i A.space b R' = spanIn R' {i g} ∧
    IsUnitIn R' (μ ^ M * i g / i f) ∧
    pullback A.space a (R'.comap i) = spanIn (R'.comap i) {f} ∧ pullback A.space b (R'.comap i) = spanIn (R'.comap i) {g}

def InvariantChartDescends : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
  (E : Subalgebra k K') (M : ℕ) (c : K),
  Transcendental i.fieldRange μ → IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ → 0 < M →
  GlobalPresentations.IsAffineChart E → IsWeightInvariant i μ E → IsUnitIn E (μ ^ M * i c) →
  GlobalPresentations.IsAffineChart (E.comap i) ∧
  (∀ l : ℤ, ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasWeight i μ l f) ∧
    ∀ R' ∈ spec E, spanIn R' {f | f ∈ R' ∧ HasWeight i μ l f} = spanIn R' S) ∧
  (∀ R' ∈ spec E, R'.comap i ∈ spec (E.comap i)) ∧
  ∀ C : Subalgebra k K,
    (GlobalPresentations.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap i = GlobalPresentations.normalization C
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
