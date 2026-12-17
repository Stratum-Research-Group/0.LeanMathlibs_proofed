import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ApproximationSeries
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

noncomputable def translation : Fin j → GlobalFrames.series j P := fun m => X m + if m = a then C π else 0

lemma isAdmissible_translation (hπ : ‖π‖ ≤ 1) : IsAdmissible ‖π‖ (translation a π) := fun m => by
  refine ⟨fun I => ?_, ?_⟩
  · unfold translation; split_ifs
    · exact isIntegral_add (isIntegral_X m) (isIntegral_C hπ) I
    · simpa using isIntegral_X m I
  · unfold translation; split_ifs <;> simp

instance instCharPSeries : CharP (GlobalFrames.series j P) p :=
  charP_of_injective_algebraMap (algebraMap P (GlobalFrames.series j P)).injective p

lemma iterate_comparison_translation (hπ : ‖π‖ < 1) (n : ℕ) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    (GlobalFrames.comparison (translation a π))^[n] f = GlobalFrames.comparison (translation a ((n : P) * π)) f := by
  have hn : ∀ n : ℕ, ‖(n : P) * π‖ ≤ ‖π‖ := fun n => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one n)
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul]
    have : translation a (0 : P) = fun m => (X m : GlobalFrames.series j P) := by
      funext m; simp [translation]
    rw [this, comp_X_eq_self]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hA1 := isAdmissible_translation a π hπ.le
    have hA2 : IsAdmissible ‖π‖ (translation a ((n : P) * π)) := fun m =>
      ⟨(isAdmissible_translation a ((n : P) * π) ((hn n).trans hπ.le) m).1,
        ((isAdmissible_translation a ((n : P) * π) ((hn n).trans hπ.le) m).2).trans (hn n)⟩
    rw [comp_comp hA1 hA2 (norm_nonneg _) hπ hf]
    congr 1
    funext m
    by_cases h : m = a
    · rw [show translation a ((n : P) * π) m = X m + C ((n : P) * π) by simp [translation, h],
        show translation a (((n + 1 : ℕ) : P) * π) m = X m + C (((n + 1 : ℕ) : P) * π) by simp [translation, h],
        comp_add hA1 (norm_nonneg _) hπ (hasBoundedCoeffs_X m) (hasBoundedCoeffs_C _), comp_X, comp_C,
        show translation a π m = X m + C π by simp [translation, h], add_assoc, ← map_add]
      push_cast; ring_nf
    · rw [show translation a ((n : P) * π) m = X m by simp [translation, h],
        show translation a (((n + 1 : ℕ) : P) * π) m = X m by simp [translation, h], comp_X]
      simp [translation, h]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
