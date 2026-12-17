import Desingularization.LogResolution.ThickLocalUniformization.GaussTupleDefs
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization

def IsUnitTimesMonomial {F : Type u} [Field F] (v : Valuation F ℝ≥0) (S : Set F) {r : ℕ} (x : Fin r → F) (b : F) : Prop :=
  ∃ e ∈ S, v e = 1 ∧ ∃ α : Fin r → ℤ, b = e * ∏ i, x i ^ α i

def centerLocalizationSet {F : Type u} [Field F] (v : Valuation F ℝ≥0) (A : Set F) : Set F := {f | ∃ g ∈ A, ∃ h ∈ A, v h = 1 ∧ f = g / h}

end Desingularization.LogResolution.ThickLocalUniformization
