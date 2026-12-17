import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationSumIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationAndDomination
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_nonunits {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {a b : K} (ha : a ∈ nonunitsIn ξ) (hb : b ∈ ξ) : a * b ∈ nonunitsIn ξ := by
  rw [← span_nonunitsIn hξ]
  have hs : b • a ∈ Submodule.span ξ (nonunitsIn ξ) :=
    Submodule.smul_mem _ (⟨b, hb⟩ : ξ) (Submodule.subset_span ha)
  have e : (⟨b, hb⟩ : ξ) • a = a * b := by
    change b * a = a * b
    ring
  exact e ▸ hs

theorem mul_pow_sub_div_pow {j f : K} (hj : j ≠ 0) {m L : ℕ} (hm : m ≤ L) : f * j ^ (L - m) / j ^ L = f / j ^ m := by
  have e : j ^ L = j ^ (L - m) * j ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [e]
  field_simp
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
