import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueMap
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesAlgClosed
open scoped NNReal Cardinal
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.GeometricFields

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation

theorem card_le_card_residueField (κ : Type u) [Field κ] : #κ ≤ #(residue (HahnSeriesField κ)) := by
  refine Cardinal.mk_le_of_injective (f := fun a => restriction (HahnSeriesField.CoefficientField a)) fun a b h => ?_
  simp only at h
  have h1 : restriction (HahnSeriesField.CoefficientField a - HahnSeriesField.CoefficientField b) = 0 := by
    rw [residue_sub (HahnSeriesField.norm_C_le a) (HahnSeriesField.norm_C_le b), h, sub_self]
  rw [← map_sub] at h1
  by_contra hab
  have h2 := (residue_eq_zero_iff (HahnSeriesField.norm_C_le _)).1 h1
  rw [HahnSeriesField.norm_C (sub_ne_zero.2 hab)] at h2
  exact lt_irrefl _ h2

theorem isSphericallyComplete_of_isAlgClosed (κ : Type u) [Field κ] [IsAlgClosed κ] :
    IsAlgClosed (HahnSeriesField κ) ∧ IsSphericallyComplete (HahnSeriesField κ) ∧ ∀ r : ℝ, 0 ≤ r → ∃ a : HahnSeriesField κ, ‖a‖ = r := by
  refine ⟨isAlgClosed_hahnSeries κ, sphericallyComplete_hahnSeries κ, fun r hr => ?_⟩
  rcases hr.lt_or_eq with hr | rfl
  · exact HahnSeriesField.exists_norm_eq hr
  · exact ⟨0, norm_zero⟩

noncomputable def cokernel (k : Type u) {κ : Type u} [Field k] [Field κ] [Algebra k κ] : κ →ₐ[k] HahnSeriesField κ :=
  { HahnSeriesField.CoefficientField with commutes' := fun c => (HahnSeriesField.algebraMap_eq c).symm }

theorem constantMap_apply {k κ : Type u} [Field k] [Field κ] [Algebra k κ] (a : κ) : cokernel k a = HahnSeriesField.CoefficientField a := rfl

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation
