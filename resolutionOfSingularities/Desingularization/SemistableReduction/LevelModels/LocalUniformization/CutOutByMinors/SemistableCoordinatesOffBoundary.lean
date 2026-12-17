import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure SemistableCoordinatesPropertiesOffBoundary : Prop where
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSemistableCoordinates C → (1 : K) ∈ πR →
    (∀ i, (C.e i : K) ∈ nonunitsIn R) ∧ (∀ l, C.y l ∈ nonunitsIn R) ∧ (∀ l, C.W l ∈ R) ∧
    nonunitsIn R = span R ({f | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ C.monoid ∧ f = monomialTerm C.e q} ∪ Set.range C.y) ∧
    (C.m = 0 → radical R πR = radical R {∏ i, (C.e i : K)})
  face : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSemistableCoordinates C → (1 : K) ∈ πR →
    ∀ (A : Finset (Fin C.r)) (B : Finset (Fin C.c)), ∃ ξ ∈ spec R,
      closureIdeal ξ R = span R ((fun i => (C.e i : K)) '' A ∪ C.y '' B) ∧ (∀ i, i ∉ A → IsUnitIn ξ (C.e i)) ∧
      (∀ l, l ∉ B → IsUnitIn ξ (C.y l)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[vk.integer] K'), IsResidueMap ξ ρ →
        Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K'
  coord : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSemistableCoordinates C → (1 : K) ∈ πR →
    ∃ D : Fin (C.r + C.c + C.d) → Derivation k K K,
      IsEtaleCoordinates R (Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W) D
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
