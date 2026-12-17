import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs

open scoped BigOperators
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

def FaceIdealPrime {k : Type u} [Field k] (vk : Valuation k NNReal) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (r c d : ℕ) (e : Fin r → Kˣ) (Q F : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K),
    IsPolytopeMonoid vk Q → LogMonomialsLinearIndependent (k := k) e Q y W → F ⊆ Q → ((1 : k), (0 : Fin r → ℤ)) ∈ F → (∀ q ∈ F, q.1 ≠ 0) →
    (∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F) → (∀ a ∈ Q, ∀ b ∈ Q, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F) →
    ∃ pF : Ideal (monoidTermAlgebra (vk := vk) e Q y W), pF.IsPrime ∧
      (∀ x : monoidTermAlgebra (vk := vk) e Q y W, ∀ q ∈ Q, (x : K) = monomialTerm e q → (x ∈ pF ↔ q ∉ F)) ∧
      pF ≤ Ideal.span {x : monoidTermAlgebra (vk := vk) e Q y W | ∃ q ∈ Q, q ∉ F ∧ (x : K) = monomialTerm e q}

end Desingularization.SemistableReduction.LevelIdeals
