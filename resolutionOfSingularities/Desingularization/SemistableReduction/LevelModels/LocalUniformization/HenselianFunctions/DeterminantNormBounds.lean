import Mathlib

open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBound

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem nnnorm_det_le_pow_card {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n F) (c : ℝ≥0)
    (h : ∀ i j, ‖A i j‖₊ ≤ c) : ‖A.det‖₊ ≤ c ^ Fintype.card n := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, nnnorm_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun i _ => h _ _)
  · rw [hs, Units.neg_smul, one_smul, nnnorm_neg, nnnorm_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun i _ => h _ _)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBound
