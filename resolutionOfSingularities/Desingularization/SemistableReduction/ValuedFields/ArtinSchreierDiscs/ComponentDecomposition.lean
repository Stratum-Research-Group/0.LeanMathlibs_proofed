import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiniteQuotient
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P]

open Classical in
noncomputable def partition (x : series j P) (m : Fin j) : series j P :=
  fun J => if ∀ m' < m, J m' = 0 then MvPowerSeries.coeff (J + Finsupp.single m 1) x else 0

lemma coeff_component (x : series j P) (m : Fin j) (J : Fin j →₀ ℕ) :
    MvPowerSeries.coeff J (partition x m) = if ∀ m' < m, J m' = 0 then MvPowerSeries.coeff (J + Finsupp.single m 1) x else 0 := by
  rfl

lemma eq_add_component (x : series j P) : x = C (constantCoeff x) + ∑ m, X m * partition x m := by
  classical
  ext K
  rw [map_add, coeff_C, map_sum]
  simp only [X_def, coeff_monomial_mul, one_mul, coeff_component]
  by_cases hK : K = 0
  · subst hK
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply]
    symm
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro h
    have := h m
    simp at this
  · rw [if_neg hK, zero_add]
    have hne : K.support.Nonempty := Finsupp.support_nonempty_iff.2 hK
    set m0 := K.support.min' hne with hm0
    have hK0 : K m0 ≠ 0 := Finsupp.mem_support_iff.1 (K.support.min'_mem hne)
    have hlt : ∀ m' < m0, K m' = 0 := fun m' hm' => by
      by_contra h
      exact absurd (K.support.min'_le m' (Finsupp.mem_support_iff.2 h)) (not_le.2 hm')
    have hle : ∀ m, Finsupp.single m 1 ≤ K ↔ K m ≠ 0 := fun m => by
      rw [Finsupp.single_le_iff]; omega
    rw [Finset.sum_eq_single m0]
    · rw [if_pos ((hle m0).2 hK0), if_pos, tsub_add_cancel_of_le ((hle m0).2 hK0)]
      intro m' hm'
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hm').symm, hlt m' hm']; rfl
    · intro m _ hm
      split_ifs with h1 h2
      · exfalso
        rcases lt_or_gt_of_ne hm with h | h
        · have := hlt m h
          exact ((hle m).1 h1) this
        · have := h2 m0 h
          rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt h)] at this
          exact hK0 (by omega)
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ m0) h

lemma hasBoundedCoeffs_component {x : series j P} (hx : IsBounded x) (m : Fin j) :
    IsBounded (partition x m) ∧ supNorm (partition x m) ≤ supNorm x := by
  have h : ∀ J, ‖MvPowerSeries.coeff J (partition x m)‖ ≤ supNorm x := fun J => by
    rw [coeff_component]; split_ifs
    · exact norm_coeff_le_supNorm hx _
    · rw [norm_zero]; exact supNorm_nonneg _
  exact ⟨⟨_, h⟩, supNorm_le (supNorm_nonneg _) h⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
