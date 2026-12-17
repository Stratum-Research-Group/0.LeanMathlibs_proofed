import Desingularization.ReductionOrder.DivXOfFirstVarNorm
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {g : PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : HasBoundedCoeffs g := ⟨1, hg⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {g : PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : supNorm g ≤ 1 := supNorm_le zero_le_one hg

lemma hasIntegralCoeffs_of_supNorm_le_one {g : PolydiscSeries j P} (hb : HasBoundedCoeffs g) (h : supNorm g ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g := fun I =>
  (norm_coeff_le_supNorm hb I).trans h

section
variable {w : Fin j → PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
include hw

lemma isAdmissibleSubst_zero : IsAdmissibleSubst 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩

lemma subst_eq_comp (g : PolydiscSeries j P) : subst w g = comp w g :=
  (comp_eq_subst (fun m => (hw m).2) g).symm

lemma hasBoundedCoeffs_subst {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) : HasBoundedCoeffs (subst w g) := by
  rw [subst_eq_comp hw]
  exact hasBoundedCoeffs_comp (isAdmissibleSubst_zero hw) le_rfl zero_le_one hg

lemma supNorm_subst_le {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) : supNorm (subst w g) ≤ supNorm g := by
  rw [subst_eq_comp hw]
  exact supNorm_comp_le (isAdmissibleSubst_zero hw) le_rfl zero_le_one hg

lemma hasIntegralCoeffs_subst {g : PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst w g) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_subst hw (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
    ((supNorm_subst_le hw (hasBoundedCoeffs_of_hasIntegralCoeffs hg)).trans (supNorm_le_one_of_hasIntegralCoeffs hg))

lemma subst_C (a : P) : subst w (C a : PolydiscSeries j P) = C a := by
  have hs := hasSubst_of_constantCoeff_eq_zero (fun m => (hw m).2)
  have : (C a : PolydiscSeries j P) = algebraMap P _ a := rfl
  rw [this, ← MvPowerSeries.substAlgHom_apply hs, (MvPowerSeries.substAlgHom hs).commutes]

end

theorem supNorm_le_supNorm_subst {p : ℕ} {w : Fin j → PolydiscSeries j P} (hq : IsQuotientPolydisc p w) {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) :
    supNorm g ≤ supNorm (subst w g) := by
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, -⟩ := hq
  have hs := hasSubst_of_constantCoeff_eq_zero (fun m => (hw m).2)
  obtain ⟨e, he, h1⟩ := hdec 1 hasBoundedCoeffs_one
  have hprod : subst w g = ∑ i, subst w (g * e i) * bas i := by
    conv_lhs => rw [← mul_one (subst w g), h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← MvPowerSeries.substAlgHom_apply hs, map_mul]; ring
  have hi : ∀ i, supNorm (g * e i) ≤ supNorm (subst w g) := by
    intro i
    have := hiso (fun i => g * e i) (fun i => hasBoundedCoeffs_mul hg (he i)) i
    rwa [← hprod] at this
  have hc : ∃ i, 1 ≤ supNorm (e i) := by
    by_contra hc; push Not at hc
    have h0 := congrArg constantCoeff h1
    rw [map_one, map_sum] at h0
    have : ‖(1 : P)‖ < 1 := by
      rw [h0]
      refine norm_sum_lt_one _ _ fun i _ => ?_
      rw [map_mul, constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hw m).2), norm_mul]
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

end Desingularization.NilpotentDerivations.OrderIdeals
