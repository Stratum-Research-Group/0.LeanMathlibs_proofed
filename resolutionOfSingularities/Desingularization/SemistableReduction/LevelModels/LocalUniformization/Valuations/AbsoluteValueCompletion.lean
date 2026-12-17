import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ConjugateInvariantTrivial
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable def absoluteValue : AbsoluteValue Ω ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp
  nonneg' x := (w x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h1 := w.map_add x y
    have : w (x + y) ≤ w x + w y := h1.trans (max_le le_self_add le_add_self)
    exact_mod_cast this

abbrev Completion : Type u := UniformSpace.Completion (WithAbs (absoluteValue w))

noncomputable def toCompletion : Ω →+* Completion w :=
  (UniformSpace.Completion.coeRingHom : WithAbs (absoluteValue w) →+* Completion w).comp
    (WithAbs.equiv (absoluteValue w)).symm.toRingHom

theorem toCompletion_apply (x : Ω) : toCompletion w x = ((WithAbs.toAbs (absoluteValue w) x : WithAbs (absoluteValue w)) : Completion w) := rfl

theorem norm_toCompletion (x : Ω) : ‖toCompletion w x‖ = w x := by
  rw [toCompletion_apply, UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq]; rfl

instance instIsUltrametricDistCompletion : IsUltrametricDist (Completion w) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have h1 : Continuous fun q : Completion w × Completion w => ‖q.1 + q.2‖ :=
      continuous_norm.comp (continuous_fst.add continuous_snd)
    have h2 : Continuous fun q : Completion w × Completion w => max ‖q.1‖ ‖q.2‖ :=
      (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
    exact isClosed_le h1 h2
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.ofAbs_add]
    show ((w (_ + _) : ℝ)) ≤ max (w _ : ℝ) (w _)
    exact_mod_cast w.map_add _ _

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
