import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncTransverseResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificMonoid
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure PrincipalBoundaryVariety (X : BirationalSpace k K) (π : IdealSheaf k K) : Prop where
  var : IsNormalSeparatedVariety X
  idl : IsCoherentIdeal X π
  pr : ∀ R ∈ X, IsPrincipalAt π R
  good : ∀ R ∈ X, (1 : K) ∈ π R → IsLogRegular π R

def IsUnitOffBoundary (X : BirationalSpace k K) (π J : IdealSheaf k K) : Prop := ∀ R ∈ X, (1 : K) ∈ π R → (1 : K) ∈ J R

def IsTransverselyCutOut (X : BirationalSpace k K) (π : IdealSheaf k K) (ξ : Subalgebra k K) (c : ℕ) : Prop :=
  ξ ∈ X ∧ (1 : K) ∈ π ξ ∧ ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ π R → IsSncTransverseClosure π ξ R c

def ClosuresPairwiseDisjoint (X : BirationalSpace k K) {h : ℕ} (ξ : Fin h → Subalgebra k K) : Prop := ∀ R ∈ X, ∀ i j, R ≤ ξ i → R ≤ ξ j → i = j
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def PrincipalBoundaryVarietyIsFrame : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π : IdealSheaf k K) (n : ℕ), PrincipalBoundaryVariety X π →
  Algebra.trdeg k K ≤ n → ∃ (F : TorusVarietyWithBoundary k K 0) (pp : BoundaryIdealPrincipal F), F.X = X ∧ F.π = π ∧
    (⟨K, 0, F, FunctionFieldModels.trivialChain F, pp⟩ : LocalizedFrame k).effectiveDim ≤ n ∧
    (∀ J, IsCoherentIdeal X J → IsUnitOffBoundary X π J → (FunctionFieldModels.trivialChain F).IsStableIdeal F.X J) ∧
    (∀ J, (FunctionFieldModels.trivialChain F).IsStableIdeal F.X J → IsCoherentIdeal X J ∧ IsUnitOffBoundary X π J) ∧ ∀ J : IdealSheaf k K, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.IsStrictlyStable (FunctionFieldModels.trivialChain F) J

def NormalizedBlowupPreservesPrincipalBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π J : IdealSheaf k K), IsNormalSeparatedVariety X → IsCoherentIdeal X π →
  (∀ R ∈ X, (1 : K) ∈ π R → IsLogRegular π R) → IsCoherentIdeal X J → IsUnitOffBoundary X π J →
  ((∀ R' ∈ normalizedBlowup X J, IsPrincipalAt (pullback X π) R') → PrincipalBoundaryVariety (normalizedBlowup X J) (pullback X π)) ∧
  ((∀ R ∈ X, IsPrincipalAt π R) → ∀ R' ∈ normalizedBlowup X J, IsPrincipalAt (pullback X π) R') ∧
  (∀ R ∈ X, (1 : K) ∈ J R → R ∈ normalizedBlowup X J ∧ pullback X π R = π R ∧ ∀ R' ∈ normalizedBlowup X J, Dominates R' R → R' = R) ∧
  (∀ R' ∈ normalizedBlowup X J, (1 : K) ∈ pullback X π R' → R' ∈ X ∧ (1 : K) ∈ π R') ∧
  (∀ ξ c, IsTransverselyCutOut X π ξ c → IsTransverselyCutOut (normalizedBlowup X J) (pullback X π) ξ c) ∧
  (∀ (h : ℕ) (ξ : Fin h → Subalgebra k K), ClosuresPairwiseDisjoint X ξ → ClosuresPairwiseDisjoint (normalizedBlowup X J) ξ) ∧
  ∀ T, BirationalSubalgebras.IsLocalSubalgebra T → (∃ R' ∈ normalizedBlowup X J, Dominates T R') → pullback (normalizedBlowup X J) (pullback X π) T = pullback X π T

def NormalizedBlowupCompIsNormalizedBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π J J' : IdealSheaf k K), IsNormalSeparatedVariety X → IsCoherentIdeal X π →
  IsCoherentIdeal X J → IsUnitOffBoundary X π J → IsCoherentIdeal (normalizedBlowup X J) J' → IsUnitOffBoundary (normalizedBlowup X J) (pullback X π) J' →
  ∃ J'', IsCoherentIdeal X J'' ∧ IsUnitOffBoundary X π J'' ∧ normalizedBlowup X J'' = normalizedBlowup (normalizedBlowup X J) J'

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
