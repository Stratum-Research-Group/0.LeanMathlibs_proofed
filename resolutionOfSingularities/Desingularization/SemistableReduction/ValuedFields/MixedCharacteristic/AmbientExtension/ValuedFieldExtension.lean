import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.CompleteAmbientField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientExtension

open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.AmbientCompletedField

theorem exists_extension {K : Type u} [Field K] (v : Valuation K ℝ≥0) (hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (ι : K →+* Ω),
      IsCompleteValuation w ∧ ∀ x, w (ι x) = v x := by
  obtain ⟨Ω₁, _, _, w₁, ι, hι⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.AmbientCompletedField.exists_extension v hv
  have hv₁ : ∃ x, w₁ x ≠ 0 ∧ w₁ x ≠ 1 := by
    obtain ⟨x, h0, h1⟩ := hv
    exact ⟨ι x, by rwa [hι], by rwa [hι]⟩
  let _ := completedFieldNonnegNorm w₁ hv₁
  let j : Ω₁ →+* completedField w₁ :=
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv (absoluteValue w₁)).symm.toRingHom
  have hj : ∀ x, ‖j x‖ = (w₁ x : ℝ) := fun x => norm_completedField w₁ x
  let _ : Algebra Ω₁ (completedField w₁) := j.toAlgebra
  have hd : DenseRange (algebraMap Ω₁ (completedField w₁)) :=
    UniformSpace.Completion.denseRange_coe.comp
      (WithAbs.equiv (absoluteValue w₁)).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  have hac : IsAlgClosed (completedField w₁) := isAlgClosed_of_denseRange hd
  refine ⟨completedField w₁, inferInstance, hac, valuation (completedField w₁), j.comp ι, complete_valuation _, fun a => ?_⟩
  rw [← hι, ← NNReal.coe_inj]
  exact hj _

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientExtension
