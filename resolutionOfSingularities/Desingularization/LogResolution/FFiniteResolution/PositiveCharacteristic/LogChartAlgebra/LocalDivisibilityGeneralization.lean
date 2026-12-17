import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]
structure LocalDivisibilityGeneralization : Prop where
  div : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m)
theorem LocalToricProperties.localDivisibilityGeneralization {k : Type u} [Field k] (h : LocalToricProperties k) : LocalDivisibilityGeneralization k := ⟨h.div, h.gen⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
