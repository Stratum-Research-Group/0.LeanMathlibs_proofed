import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HasseDerivativeBounds
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P]

noncomputable abbrev normalClosureField (F : IntermediateField E P) : NormedAlgebra E F :=
  { (inferInstance : Algebra E F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : P)‖ ≤ ‖c‖ * ‖(x : P)‖
      rw [IntermediateField.coe_smul, norm_smul] }

lemma norm_eq_spectralValue {x : P} (hx : _root_.IsIntegral E x) :
    ‖x‖ = spectralValue (minpoly E x) := by
  let _ := normalClosureField (IntermediateField.adjoin E {x})
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx
  have h := NormedAlgebra.norm_eq_spectralNorm E (IntermediateField.AdjoinSimple.gen E x)
  have e : minpoly E (IntermediateField.AdjoinSimple.gen E x) = minpoly E x := by
    rw [← minpoly.algHom_eq (IntermediateField.adjoin E {x}).val Subtype.val_injective]; rfl
  rw [spectralNorm, e] at h
  exact h

theorem norm_algHom_apply (g : P ≃ₐ[E] P) {x : P} (hx : _root_.IsIntegral E x) : ‖g x‖ = ‖x‖ := by
  rw [norm_eq_spectralValue hx, norm_eq_spectralValue (hx.map g), minpoly.algEquiv_eq]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
