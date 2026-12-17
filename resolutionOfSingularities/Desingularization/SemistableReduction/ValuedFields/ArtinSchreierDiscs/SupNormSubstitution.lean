import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralSeriesSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasBoundedCoeffs_of_isIntegral {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : IsBounded g := ⟨1, hg⟩

lemma supNorm_le_one_of_isIntegral {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : supNorm g ≤ 1 := supNorm_le zero_le_one hg

lemma isIntegral_of_sup_norm_le {g : series j P} (hb : IsBounded g) (h : supNorm g ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g := fun I =>
  (norm_coeff_le_supNorm hb I).trans h

section
variable {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
include hw

lemma isAdmissible_series : IsAdmissible 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩

lemma subst_eq_comp (g : series j P) : subst w g = comparison w g :=
  (comp_eq_subst (fun m => (hw m).2) g).symm

lemma isBounded_subst {g : series j P} (hg : IsBounded g) : IsBounded (subst w g) := by
  rw [subst_eq_comp hw]
  exact hasBoundedCoeffs_comp (isAdmissible_series hw) le_rfl zero_le_one hg

lemma supNorm_subst_le {g : series j P} (hg : IsBounded g) : supNorm (subst w g) ≤ supNorm g := by
  rw [subst_eq_comp hw]
  exact supNorm_comp_le (isAdmissible_series hw) le_rfl zero_le_one hg

lemma isIntegral_subst {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (subst w g) :=
  isIntegral_of_sup_norm_le (isBounded_subst hw (hasBoundedCoeffs_of_isIntegral hg))
    ((supNorm_subst_le hw (hasBoundedCoeffs_of_isIntegral hg)).trans (supNorm_le_one_of_isIntegral hg))

lemma subst_C (a : P) : subst w (C a : series j P) = C a := by
  have hs := hasSubst_C (fun m => (hw m).2)
  have h : (C a : series j P) = algebraMap P _ a := rfl
  rw [h, ← substAlgHom_apply hs, (substAlgHom hs).commutes]

end

theorem supNorm_le_supNorm_subst {p : ℕ} {w : Fin j → series j P} (hq : IsQuotient p w) {g : series j P} (hg : IsBounded g) :
    supNorm g ≤ supNorm (subst w g) := by
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, -⟩ := hq
  have hs := hasSubst_C (fun m => (hw m).2)
  obtain ⟨e, he, h1⟩ := hdec 1 hasBoundedCoeffs_one
  have hprod : subst w g = ∑ i, subst w (g * e i) * bas i := by
    conv_lhs => rw [← mul_one (subst w g), h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← substAlgHom_apply hs, map_mul]
    ring
  have hi : ∀ i, supNorm (g * e i) ≤ supNorm (subst w g) := by
    intro i
    have := hiso (fun i => g * e i) (fun i => hasBoundedCoeffs_mul hg (he i)) i
    rwa [← hprod] at this
  have hc : ∃ i, 1 ≤ supNorm (e i) := by
    by_contra hc
    push Not at hc
    have h0 := congrArg constantCoeff h1
    rw [map_one, map_sum] at h0
    have : ‖(1 : P)‖ < 1 := by
      rw [h0]
      refine norm_sum_lt _ _ fun i _ => ?_
      rw [map_mul, constantCoeff_subst (fun m => (hw m).2), norm_mul]
      calc ‖constantCoeff (e i)‖ * ‖constantCoeff (bas i)‖ ≤ supNorm (e i) * 1 := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (supNorm_nonneg _)
            · rw [← coeff_zero_eq_constantCoeff_apply]; exact norm_coeff_le_supNorm (he i) 0
            · rw [← coeff_zero_eq_constantCoeff_apply]; exact hbas i 0
        _ < 1 := by rw [mul_one]; exact hc i
    simp at this
  obtain ⟨i, hi1⟩ := hc
  calc supNorm g = supNorm g * 1 := (mul_one _).symm
    _ ≤ supNorm g * supNorm (e i) := mul_le_mul_of_nonneg_left hi1 (supNorm_nonneg _)
    _ = supNorm (g * e i) := (supNorm_mul hg (he i)).symm
    _ ≤ supNorm (subst w g) := hi i

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
