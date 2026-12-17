import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IntegralClosureAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u
variable (k : Type u) [CommRing k]
structure KrullDomainProperties : Prop where
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x : K}, IsChartPoint R →
    (x ∈ R ↔ ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → x ∈ ξ)
  fin : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsNoetherianRing A → f ∈ A → f ≠ 0 →
    {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f}.Finite
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {f : K}, IsChartPoint R → f ∈ R → f ≠ 0 → ξ ∈ spec R →
    ¬ IsUnitIn ξ f → (IsDiscreteValuationRing ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ)
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {f : K}, IsChartPoint R → f ∈ nonUnitsIn R → f ≠ 0 →
    ∃ ξ ∈ spec R, IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f
  val : ∀ {K : Type u} [Field K] [Algebra k K] {ξ : Subalgebra k K}, IsFractionField ξ → IsDiscreteValuationRing ξ → IsValuationSubalgebra ξ
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
