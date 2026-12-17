import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SmallPeriodicSubstitutions
import Desingularization.CompleteValuedFields.DividedDifferenceNorm
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_single_mul (b : Fin j) (y z : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff (Finsupp.single b 1) (y * z) =
      coeff (Finsupp.single b 1) y * constantCoeff z + constantCoeff y * coeff (Finsupp.single b 1) z := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map]
  rw [Finset.Nat.antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply]
  ring

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma norm_mul_sub_mul_le {x x' y y' : P} {ε : ℝ} (hx : ‖x - x'‖ ≤ ε) (hy : ‖y - y'‖ ≤ ε) (hy1 : ‖y‖ ≤ 1)
    (hx1 : ‖x'‖ ≤ 1) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy1).trans hx
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy

theorem IsSmallPeriodicSubstitution.exists_differenceOperator_D_eq_one (H : IsSmallPeriodicSubstitution p τ a₀) :
    ∃ h : BoundedSeries j P, H.differenceOperator.D h = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 ∧
      ∀ b, ‖coeff (Finsupp.single b 1) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if b = a₀ then 1 else 0)‖ ≤
        ‖constantCoeff (τ a₀)‖ := by
  set π := constantCoeff (τ a₀) with hπdef
  have hp2 := hp.out.two_le
  have hτ := H.isAdmissible
  have hX : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1)) := isIntegral_X_pow a₀ (p - 1)
  have hcl := iterate_differenceQuotient_sub_displacementDerivation_le τ π hτ (norm_nonneg _) H.lt H.ne H.lt.le H.disp hX
  let xP : BoundedSeries j P := ⟨X a₀ ^ (p - 1), ⟨1, hX⟩⟩
  set A := (differenceQuotient τ π)^[p - 1] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))
  set g := (differenceQuotient τ π)^[p - 2] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))
  have hq : ((p - 1).factorial : P) ≠ 0 := (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) (by omega)).ne_zero
  have hq1 : ‖((p - 1).factorial : P)‖ = 1 := Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_natCast_eq_one hq
  have hA0 : ‖constantCoeff A - ((p - 1).factorial : P)‖ ≤ ‖π‖ := by
    have := (hcl (p - 1)).2.2 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_iterate_pred_displacementDerivation_X_pow τ a₀ H.ne] at this
  have hAn : ‖constantCoeff A‖ = 1 := by
    have hlt : ‖constantCoeff A - ((p - 1).factorial : P)‖ < ‖((p - 1).factorial : P)‖ := by
      rw [hq1]; exact hA0.trans_lt H.lt
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
    rw [sub_add_cancel, max_eq_right hlt.le, hq1] at this; exact this
  obtain ⟨A', hA'i, hAA'⟩ := exists_isIntegral_mul_eq_one (hcl (p - 1)).1 hAn
  let Ab : BoundedSeries j P := H.differenceOperator.D^[p - 1] xP
  have hAb : (Ab : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = A := H.coe_differenceOperator_D_iterate (p - 1) xP
  let A'b : BoundedSeries j P := ⟨A', ⟨1, hA'i⟩⟩
  have hinv : A'b * Ab = 1 := Subtype.ext (by
    show A' * (Ab : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1; rw [hAb, mul_comm, hAA'])
  have hDAb : H.differenceOperator.D Ab = 0 := by
    show H.differenceOperator.D (H.differenceOperator.D^[p - 1] xP) = 0
    rw [← Function.iterate_succ_apply' H.differenceOperator.D, show (p - 1).succ = p by omega]; exact H.differenceOperator.iterate_divDiff_prime_eq_zero xP
  let h0 : BoundedSeries j P := H.differenceOperator.D^[p - 2] xP * A'b
  have hDh0 : H.differenceOperator.D h0 = 1 := by
    show H.differenceOperator.D (H.differenceOperator.D^[p - 2] xP * A'b) = 1
    rw [H.differenceOperator.divDiff_mul, H.differenceOperator.divDiff_eq_zero_of_mul_eq_one hinv hDAb, mul_zero, zero_add, H.differenceOperator.endo_eq_self_of_divDiff_eq_zero (H.differenceOperator.divDiff_eq_zero_of_mul_eq_one hinv hDAb),
      ← Function.iterate_succ_apply' H.differenceOperator.D, show (p - 2).succ = p - 1 by omega, mul_comm, hinv]
  have hh0 : (h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = g * A' := by
    show ((H.differenceOperator.D^[p - 2] xP : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * A' = _
    rw [H.coe_differenceOperator_D_iterate]
  refine ⟨h0 - algebraMap P (BoundedSeries j P) (constantCoeff (h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), ?_, ?_, ?_, fun b => ?_⟩
  · rw [H.differenceOperator.divDiff_sub, hDh0, H.differenceOperator_D_algebraMap, sub_zero]
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) _)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, hh0, sub_eq_add_neg]
    have hgA : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g * A') := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (hcl (p - 2)).1 hA'i
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hgA (fun I => ?_)
    rw [map_neg, norm_neg]
    exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hgA)) I
  · show constantCoeff ((h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) _) = 0
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_sub, constantCoeff_C, sub_self]
  · show ‖coeff (Finsupp.single b 1) ((h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) _) - _‖ ≤ _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_sub, coeff_C, if_neg (by simp), sub_zero, hh0, coeff_single_mul]
    set q : P := ((p - 1).factorial : P)
    have hα : constantCoeff A * constantCoeff A' = 1 := by rw [← map_mul, hAA', map_one]
    have hα0 : constantCoeff A ≠ 0 := by intro h; rw [h, norm_zero] at hAn; exact zero_ne_one hAn
    have hA'0 : constantCoeff A' = (constantCoeff A)⁻¹ := eq_inv_of_mul_eq_one_right hα
    have hy : ‖constantCoeff A' - q⁻¹‖ ≤ ‖π‖ := by
      rw [hA'0, inv_sub_inv hα0 hq, norm_div, norm_mul, hAn, hq1, one_mul, div_one, norm_sub_rev]
      exact hA0
    have hsc := iterate_sub_two_displacementDerivation_X_pow (p := p) τ a₀ H.ne hp2
    have hγb : ‖coeff (Finsupp.single b 1) g - (if b = a₀ then q else 0)‖ ≤ ‖π‖ := by
      have := (hcl (p - 2)).2.2 (Finsupp.single b 1)
      rwa [map_sub, hsc.2 b] at this
    have hγ0 : ‖constantCoeff g‖ ≤ ‖π‖ := by
      have := (hcl (p - 2)).2.2 0
      rwa [coeff_zero_eq_constantCoeff_apply, map_sub, hsc.1, sub_zero] at this
    have ht : (if b = a₀ then (1 : P) else 0) = (if b = a₀ then q else 0) * q⁻¹ := by
      split_ifs <;> simp [hq]
    rw [ht]
    have e : coeff (Finsupp.single b 1) g * constantCoeff A' + constantCoeff g * coeff (Finsupp.single b 1) A' -
        (if b = a₀ then q else 0) * q⁻¹ =
        (coeff (Finsupp.single b 1) g * constantCoeff A' - (if b = a₀ then q else 0) * q⁻¹) +
          constantCoeff g * coeff (Finsupp.single b 1) A' := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine norm_mul_sub_mul_le hγb hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hA'i) ?_
      split_ifs
      · rw [hq1]
      · simp
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hA'i _)).trans hγ0

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
