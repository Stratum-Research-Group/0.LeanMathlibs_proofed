import Desingularization.SemistableReduction.LevelSubgroups.HasseDerivativeBounds
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P]

noncomputable abbrev normedAlgebraIntermediateField (F : IntermediateField E P) : NormedAlgebra E F :=
  { (inferInstance : Algebra E F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : P)‖ ≤ ‖c‖ * ‖(x : P)‖
      rw [IntermediateField.coe_smul, norm_smul] }

lemma norm_eq_spectralValue_minpoly {x : P} (hx : IsIntegral E x) :
    ‖x‖ = spectralValue (minpoly E x) := by
  let _ := normedAlgebraIntermediateField (IntermediateField.adjoin E {x})
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx
  have h := NormedAlgebra.norm_eq_spectralNorm E (IntermediateField.AdjoinSimple.gen E x)
  have e : minpoly E (IntermediateField.AdjoinSimple.gen E x) = minpoly E x := by
    rw [← minpoly.algHom_eq (IntermediateField.adjoin E {x}).val Subtype.val_injective]; rfl
  rw [spectralNorm, e] at h
  exact h

theorem norm_algEquiv_apply_of_isIntegral (g : P ≃ₐ[E] P) {x : P} (hx : IsIntegral E x) : ‖g x‖ = ‖x‖ := by
  rw [norm_eq_spectralValue_minpoly hx, norm_eq_spectralValue_minpoly (hx.map g), minpoly.algEquiv_eq]

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
