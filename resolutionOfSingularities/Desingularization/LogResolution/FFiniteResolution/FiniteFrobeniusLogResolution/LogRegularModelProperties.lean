import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelSncPoints
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def ExistsBlowupWithSncLevelIdeal (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π : IdealSheaf k K),
  Algebra.trdeg k K ≤ n → PrincipalBoundaryVariety X π →
  ∃ (I₁ σ : IdealSheaf k K) (N : ℕ), IsCoherentIdeal X I₁ ∧ IsUnitOffBoundary X π I₁ ∧ PrincipalBoundaryVariety (normalizedBlowup X I₁) (pullback X π) ∧
    IsCoherentIdeal (normalizedBlowup X I₁) σ ∧ (∀ R ∈ normalizedBlowup X I₁, IsPrincipalAt σ R) ∧ IsUnitOffBoundary (normalizedBlowup X I₁) (pullback X π) σ ∧
    (∀ R ∈ normalizedBlowup X I₁, (1 : K) ∉ σ R → IsLogRegular (pullback X π) R) ∧ 0 < N ∧
    ∀ R ∈ X, IsSimpleNormalCrossingsAt π R → R ∈ normalizedBlowup X I₁ ∧ powIdeal σ N R ⊆ pullback X π R

def ExistsLogRegularModelContaining (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π σ : IdealSheaf k K)
  (G : Set (Subalgebra k K)) (N : ℕ), Algebra.trdeg k K ≤ n → PrincipalBoundaryVariety X π → IsCoherentIdeal X σ →
  (∀ R ∈ X, IsPrincipalAt σ R) → IsUnitOffBoundary X π σ → (∀ R ∈ X, (1 : K) ∉ σ R → IsLogRegular π R) → 0 < N → G ⊆ X →
  (∀ R ∈ G, powIdeal σ N R ⊆ π R) →
  ∃ I, IsCoherentIdeal X I ∧ IsUnitOffBoundary X π I ∧ (∀ R ∈ normalizedBlowup X I, IsLogRegular (pullback X π) R) ∧ G ⊆ normalizedBlowup X I

def LogRegularModelOfPrincipalLevelIdeal (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π σ : IdealSheaf k K)
  (G : Set (Subalgebra k K)) (N : ℕ), Algebra.trdeg k K ≤ n → PrincipalBoundaryVariety X π → IsCoherentIdeal X σ →
  (∀ R ∈ X, IsPrincipalAt σ R) → IsUnitOffBoundary X π σ → (∀ R ∈ X, (1 : K) ∉ σ R → IsLogRegular π R) → 0 < N → G ⊆ X →
  (∀ R ∈ G, powIdeal σ N R ⊆ π R) → (∀ R ∈ X, IsPrincipalAt (addIdeal (powIdeal σ (2 * N)) π) R) →
  ∃ I, IsCoherentIdeal X I ∧ IsUnitOffBoundary X π I ∧ (∀ R ∈ normalizedBlowup X I, IsLogRegular (pullback X π) R) ∧ G ⊆ normalizedBlowup X I

def LevelBlowupProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π σ : IdealSheaf k K)
  (G : Set (Subalgebra k K)) (N : ℕ), PrincipalBoundaryVariety X π → IsCoherentIdeal X σ →
  (∀ R ∈ X, IsPrincipalAt σ R) → IsUnitOffBoundary X π σ → (∀ R ∈ X, (1 : K) ∉ σ R → IsLogRegular π R) → 0 < N → G ⊆ X →
  (∀ R ∈ G, powIdeal σ N R ⊆ π R) →
  let l := addIdeal (powIdeal σ (2 * N)) π
  IsCoherentIdeal X l ∧ IsUnitOffBoundary X π l ∧ PrincipalBoundaryVariety (normalizedBlowup X l) (pullback X π) ∧ IsCoherentIdeal (normalizedBlowup X l) (pullback X σ) ∧
    (∀ R ∈ normalizedBlowup X l, IsPrincipalAt (pullback X σ) R) ∧ IsUnitOffBoundary (normalizedBlowup X l) (pullback X π) (pullback X σ) ∧
    (∀ R ∈ normalizedBlowup X l, (1 : K) ∉ pullback X σ R → IsLogRegular (pullback X π) R) ∧ G ⊆ normalizedBlowup X l ∧
    (∀ R ∈ G, powIdeal (pullback X σ) N R ⊆ pullback X π R) ∧
    (∀ R ∈ normalizedBlowup X l, IsPrincipalAt (addIdeal (powIdeal (pullback X σ) (2 * N)) (pullback X π)) R)

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
