import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.IrreducibleUniformizer
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem isDiscreteValuationRingIntegerOfDiscrete : IsDiscreteValuationRingIntegerOfDiscrete.{u} := by
  intro k _ vk _ htop
  have hj : Function.Injective vk.integer.subtype := Subtype.val_injective
  have him : ∀ x : k, (∃ y : vk.integer, vk.integer.subtype y = x) ↔
      (x ∈ (⊤ : Subfield k) ∧ vk x ≤ 1) := fun x =>
    ⟨by rintro ⟨y, rfl⟩; exact ⟨trivial, y.2⟩, fun h => ⟨⟨x, h.2⟩, rfl⟩⟩
  have unif : ∀ x ∈ (⊤ : Subfield k), vk x < 1 →
      ∃ y ∈ (⊤ : Subfield k), vk y ≤ 1 ∧ x = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk * y := by
    have h := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.unif (vk := vk)
    rw [htop] at h
    exact h
  exact ⟨Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.isDiscreteValuationRing_of_uniformizer vk ⊤ vk.integer.subtype hj him (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) trivial
      (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)) (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)) unif,
    fun _ => Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.irreducible_of_map_eq_uniformizer vk ⊤ vk.integer.subtype hj him (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)
      (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)) (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)) unif rfl⟩

end Desingularization.SemistableReduction.LevelIdeals
