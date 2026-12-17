import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.IsometryOfSeparable
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable def extendedValuation : AbsoluteValue Ω ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (w x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h1 := w.map_add x y
    have : w (x + y) ≤ w x + w y := h1.trans (max_le le_self_add le_add_self)
    exact_mod_cast this

abbrev completion : Type u := UniformSpace.Completion (WithAbs (extendedValuation w))

noncomputable def inclusion : Ω →+* completion w :=
  (UniformSpace.Completion.coeRingHom : WithAbs (extendedValuation w) →+* completion w).comp
    (WithAbs.equiv (extendedValuation w)).symm.toRingHom

theorem embedding_apply (x : Ω) : inclusion w x = ((WithAbs.toAbs (extendedValuation w) x : WithAbs (extendedValuation w)) : completion w) := rfl

theorem norm_embedding (x : Ω) : ‖inclusion w x‖ = w x := by
  rw [embedding_apply, UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]; rfl

instance instIsUltrametricDistCompletion : IsUltrametricDist (completion w) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have h1 : Continuous fun q : completion w × completion w => ‖q.1 + q.2‖ :=
      continuous_norm.comp (continuous_fst.add continuous_snd)
    have h2 : Continuous fun q : completion w × completion w => max ‖q.1‖ ‖q.2‖ :=
      (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
    exact isClosed_le h1 h2
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.ofAbs_add]
    show ((w (_ + _) : ℝ)) ≤ max (w _ : ℝ) (w _)
    exact_mod_cast w.map_add _ _

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
