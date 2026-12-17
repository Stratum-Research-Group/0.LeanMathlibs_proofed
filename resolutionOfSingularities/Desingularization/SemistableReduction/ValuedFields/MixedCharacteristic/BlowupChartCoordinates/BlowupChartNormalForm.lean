import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.BlowupChartRegular
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.ChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.GroundField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.ApproximationValuationBound
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm

theorem blowupChart_normalForm : HasChartReduction.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG K n H LL Lf Cf hS1 e τ₂ hτ₂ hgood
  have : IsAlgClosed k := hG.1
  have hgf := TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) hG
  have : IsAlgClosed (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) := hgf.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) := InfinitePerfectField.of_perfectField _
  obtain ⟨-, θf, Gf, h1, h2, h3, h4, -, h5⟩ := ValuationCharts.ChartConstruction.standard_form hgf Lf Cf
  have hstd : IsStandard (Tilting.tiltFieldValuation p w) Cf θf Gf := ⟨h1, h2, h3, h4, h5⟩
  have hθR : θf ∈ Cf.R := by
    rw [← SetLike.mem_coe, h5]
    exact ⟨θf, Algebra.mem_sup_right (Algebra.subset_adjoin rfl), 1, one_mem _, map_one _, by simp⟩
  obtain ⟨E, τ, τf, -, -, hτ, hD⟩ := hS1.datum
  have hτK : ∀ i, Tilting.untiltField p w (τf i) ∈ K := fun i => by
    rw [hτ i]
    exact (τ i).2.1
  obtain ⟨θt, hθt, hθtN⟩ := exists_close_of_flat hτK
    ((hD.ring _ (Cf.le_one hθR)).1 (hS1.model.2.2.1 (Cf.mem_field hθR)))
  exact blowupChart_regular hG Tilting.MixedCharValuedField.wp_ne Tilting.MixedCharValuedField.wp_lt (exists_isAlgClosedNontrivialCountableValued_extension (p := p) (w := w))
    (isAlgClosedNontrivialCountableValued (p := p) (w := w) k) hS1.vff Cf hstd e τ₂ hτ₂ hgood
    (fun δ hδ => le_valuation_of_approx hS1.eta.1 hS1.eta.2 hS1.pi hδ)
    hS1.model.2.2.2.2.2.1 hS1.model.2.2.2.2.2.2 θt hθt hθtN

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
