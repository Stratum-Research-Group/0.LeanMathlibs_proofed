import Desingularization.SemistableReduction.InitialFrames.FrobeniusRootExpansion
import Desingularization.SemistableReduction.InitialFrames.EmptySumRenaming
import Desingularization.SemistableReduction.PthRootSeries.IsometryEquivEval
import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionBounds
import Desingularization.SemistableReduction.InitialFrames.IsometricExtension
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma norm_evalAt_lt_one_of_norm_coeff_le_one {σ : Type} [Finite σ] {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1)
    (h0 : constantCoeff f = 0) {u : σ → Q} (hu : ∀ l, ‖u l‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum u f‖ < 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hu
  have key : ‖Desingularization.NonarchimedeanAnalysis.evalTsum u f‖ ≤ ρ := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hρ0 fun I => ?_
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul, norm_zero]
      exact hρ0
    · rw [norm_mul]
      have h1 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I‖ ≤ ρ ^ I.degree := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hρ I
      have hdeg : 1 ≤ I.degree := by
        rcases Nat.eq_zero_or_pos I.degree with h | h
        · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
        · exact h
      have h2 : ρ ^ I.degree ≤ ρ := by
        calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hdeg
          _ = ρ := pow_one ρ
      calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I‖ ≤ 1 * ρ :=
            mul_le_mul (hf I) (h1.trans h2) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
  exact key.trans_lt hρ1

end

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
