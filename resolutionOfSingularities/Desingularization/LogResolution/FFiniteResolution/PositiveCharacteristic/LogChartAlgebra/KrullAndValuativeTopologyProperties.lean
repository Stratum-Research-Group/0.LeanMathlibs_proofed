import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k]
structure KrullProperty : Prop where
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x : K}, IsPoint R →
    (x ∈ R ↔ ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → x ∈ ξ)
  fin : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsNoetherianRing A → f ∈ A → f ≠ 0 →
    {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f}.Finite
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {f : K}, IsPoint R → f ∈ R → f ≠ 0 → ξ ∈ spec R →
    ¬ IsUnitIn ξ f → (IsDiscreteValuationRing ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ)
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {f : K}, IsPoint R → f ∈ nonUnitsIn R → f ≠ 0 →
    ∃ ξ ∈ spec R, IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f
  val : ∀ {K : Type u} [Field K] [Algebra k K] {ξ : Subalgebra k K}, IsFractionSubalgebra ξ → IsDiscreteValuationRing ξ → IsValuationSubalgebra ξ
def IdealNormsSeparateTube : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} {w w' : SeminormPoint k K},
  F.IsNormalizedBlowup W → IsOpenIn V W → w ∈ F.tube V → w' ∈ F.tube V → idealNorm F.X F.π w < 1 →
  (∀ J, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) → idealNorm V J w = idealNorm V J w') → w = w'
def IsCompactOnChartTubes : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {A},
  F.IsNormalizedBlowup W → IsAffineChart A → spec A ⊆ W → @IsCompact _ F.normTopology (F.normalizedTube ∩ F.tube (spec A))
structure ValuativeSpaceTopology : Prop where
  cont : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {J}, F.IsNormalizedBlowup W → IsCoherentIdeal W J →
    @ContinuousOn _ _ F.normTopology _ (idealNorm W J) F.normalizedTube
  cont_open : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} {J}, F.IsNormalizedBlowup W →
    IsOpenIn V W → IsCoherentIdeal V J → @ContinuousOn _ _ F.normTopology _ (idealNorm V J) (F.normalizedTube ∩ F.tube V)
  cont_fun : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {A} {f : K}, F.IsNormalizedBlowup W →
    IsAffineChart A → spec A ⊆ W → f ∈ A → @ContinuousOn _ _ F.normTopology _ (fun w => w.v f) (F.normalizedTube ∩ F.tube (spec A))
  compact : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K}, F.IsNormalizedBlowup W → IsOpenIn V W →
    @IsCompact _ F.normTopology (F.normalizedTube ∩ F.tube V)
  lcompact : ValuationLocusCompact k
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
