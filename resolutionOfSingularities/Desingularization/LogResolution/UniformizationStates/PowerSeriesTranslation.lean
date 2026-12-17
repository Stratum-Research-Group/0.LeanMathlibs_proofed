import Desingularization.LogResolution.UniformizationStates.ArtinSchreierExpansion
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

noncomputable def translation : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + if m = a then C π else 0

lemma isAdmissibleSubst_translation (hπ : ‖π‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (translation a π) := fun m => by
  refine ⟨fun I => ?_, ?_⟩
  · unfold translation
    split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C hπ) I
    · simpa using Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m I
  · unfold translation
    split_ifs <;> simp

instance instCharPPolydiscSeries : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p

lemma comp_translation_iterate (hπ : ‖π‖ < 1) (n : ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π))^[n] f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a ((n : P) * π)) f := by
  have hn : ∀ n : ℕ, ‖(n : P) * π‖ ≤ ‖π‖ := fun n => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one n)
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul]
    have h0 : translation a (0 : P) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m
      simp [translation]
    rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hA1 := isAdmissibleSubst_translation a π hπ.le
    have hA2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (translation a ((n : P) * π)) := fun m =>
      ⟨(isAdmissibleSubst_translation a ((n : P) * π) ((hn n).trans hπ.le) m).1,
        ((isAdmissibleSubst_translation a ((n : P) * π) ((hn n).trans hπ.le) m).2).trans (hn n)⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA1 hA2 (norm_nonneg _) hπ hf]
    congr 1
    funext m
    by_cases h : m = a
    · rw [show translation a ((n : P) * π) m = X m + C ((n : P) * π) by simp [translation, h],
        show translation a (((n + 1 : ℕ) : P) * π) m = X m + C (((n + 1 : ℕ) : P) * π) by
          simp [translation, h],
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA1 (norm_nonneg _) hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
        show translation a π m = X m + C π by simp [translation, h], add_assoc, ← map_add]
      push_cast
      ring_nf
    · rw [show translation a ((n : P) * π) m = X m by simp [translation, h],
        show translation a (((n + 1 : ℕ) : P) * π) m = X m by simp [translation, h], Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      simp [translation, h]

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients
