import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ClosureIdealResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutOutProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableOfSemistableStratum
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {R ξ : Subalgebra vk.integer K}

theorem derivation_mem_of_mem_spec (hξ : ξ ∈ spec R) (D : Derivation k K K) (hDR : ∀ g ∈ R, D g ∈ R) : ∀ g ∈ ξ, D g ∈ ξ := by
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξ
  intro g hg
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ).2.2 g hg
  have hs0 : s ≠ 0 := hsu.2.1
  have e : D (a / s) = s⁻¹ * (D a - a / s * D s) := by
    have h1 : a = a / s * s := by rw [div_mul_cancel₀ _ hs0]
    have h2 : D a = a / s * D s + s * D (a / s) := by
      conv_lhs => rw [h1]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h2]; field_simp; ring
  rw [e]
  exact ξ.mul_mem hsu.2.2 (ξ.sub_mem (hRξ (hDR a ha)) (ξ.mul_mem hg (hRξ (hDR s hs))))
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutOutProperties
