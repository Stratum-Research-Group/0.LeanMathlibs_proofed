import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesSeparable
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.IsometricConjugates
open Desingularization.LogResolution.LocalMonomialization

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def absoluteValueOfValuation : AbsoluteValue Ω ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (w x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h1 := w.map_add x y
    have : w (x + y) ≤ w x + w y := h1.trans (max_le le_self_add le_add_self)
    exact_mod_cast this

abbrev ValuationCompletion : Type u := UniformSpace.Completion (WithAbs (absoluteValueOfValuation w))

noncomputable def toCompletion : Ω →+* ValuationCompletion w :=
  (UniformSpace.Completion.coeRingHom : WithAbs (absoluteValueOfValuation w) →+* ValuationCompletion w).comp
    (WithAbs.equiv (absoluteValueOfValuation w)).symm.toRingHom

theorem toCompletion_apply (x : Ω) : toCompletion w x = ((WithAbs.toAbs (absoluteValueOfValuation w) x : WithAbs (absoluteValueOfValuation w)) : ValuationCompletion w) := rfl

theorem norm_toCompletion (x : Ω) : ‖toCompletion w x‖ = w x := by
  rw [toCompletion_apply, UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]; rfl

instance instIsUltrametricDistValuationCompletion : IsUltrametricDist (ValuationCompletion w) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have h1 : Continuous fun q : ValuationCompletion w × ValuationCompletion w => ‖q.1 + q.2‖ :=
      continuous_norm.comp (continuous_fst.add continuous_snd)
    have h2 : Continuous fun q : ValuationCompletion w × ValuationCompletion w => max ‖q.1‖ ‖q.2‖ :=
      (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
    exact isClosed_le h1 h2
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.ofAbs_add]
    show ((w (_ + _) : ℝ)) ≤ max (w _ : ℝ) (w _)
    exact_mod_cast w.map_add _ _

end Desingularization.LogResolution.Henselization.IsometricConjugates
