import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] (p : ℕ) {KY Kb : Type u} [Field KY] [Algebra Λ KY] [Field Kb]
  [Algebra (Λ ⧸ Ideal.span {(p : Λ)}) Kb]

structure SpecialFiberEmbedding (FY : EquivariantBoundaryVariety Λ KY 0) (Fk : EquivariantBoundaryVariety (Λ ⧸ Ideal.span {(p : Λ)}) Kb 0) where
  η : Subalgebra Λ KY
  mem : η ∈ FY.X
  ρ : η →+* Kb
  surj : Function.Surjective ρ
  base : ∀ c : Λ, ρ (algebraMap Λ η c) = algebraMap (Λ ⧸ Ideal.span {(p : Λ)}) Kb (Ideal.Quotient.mk _ c)
  ker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : KY)
  le : ∀ R ∈ FY.X, ¬ IsUnitIn R (p : KY) → R ≤ η
  pts : ∀ Rb : Subalgebra (Λ ⧸ Ideal.span {(p : Λ)}) Kb, Rb ∈ Fk.X ↔
    ∃ R ∈ FY.X, R ≤ η ∧ (Rb : Set Kb) = ρ '' {x : η | (x : KY) ∈ R}
  π_eq : ∀ R ∈ FY.X, R ≤ η → ∀ Rb ∈ Fk.X, (Rb : Set Kb) = ρ '' {x : η | (x : KY) ∈ R} →
    Fk.π Rb = ρ '' {x : η | (x : KY) ∈ FY.π R}

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
