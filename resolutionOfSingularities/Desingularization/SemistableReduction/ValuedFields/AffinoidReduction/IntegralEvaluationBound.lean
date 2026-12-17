import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RecursiveRootApproximation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TowerLayerRing
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IsometricEquiv
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSeries
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SubstitutionEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma eval_mem_disk_of_integral {σ : Type} [Finite σ] {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1)
    (h0 : constantCoeff f = 0) {u : σ → Q} (hu : ∀ l, ‖u l‖ < 1) : ‖evalAt u f‖ < 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hu
  have key : ‖evalAt u f‖ ≤ ρ := by
    rw [eval_eq_tsum]
    refine norm_tsum_le_of_le hρ0 fun I => ?_
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul, norm_zero]
      exact hρ0
    · rw [norm_mul]
      have h1 : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial u I‖ ≤ ρ ^ I.degree := norm_monomial_le hρ0 hρ I
      have hdeg : 1 ≤ I.degree := by
        rcases Nat.eq_zero_or_pos I.degree with h | h
        · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
        · exact h
      have h2 : ρ ^ I.degree ≤ ρ := by
        calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hdeg
          _ = ρ := pow_one ρ
      calc ‖coeff I f‖ * ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial u I‖ ≤ 1 * ρ :=
            mul_le_mul (hf I) (h1.trans h2) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
  exact key.trans_lt hρ1

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
