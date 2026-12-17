import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PerturbationHypotheses
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrderAtPrime
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_single_mul (b : Fin j) (y z : GlobalFrames.series j P) :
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
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → GlobalFrames.series j P} {a₀ : Fin j}

lemma norm_sub_mul_le {x x' y y' : P} {ε : ℝ} (hx : ‖x - x'‖ ≤ ε) (hy : ‖y - y'‖ ≤ ε) (hy1 : ‖y‖ ≤ 1)
    (hx1 : ‖x'‖ ≤ 1) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy1).trans hx
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy

theorem PerturbationHypotheses.exists_solution (H : PerturbationHypotheses p τ a₀) :
    ∃ h : baseAlgebra j P, H.support.D h = 1 ∧ GlobalFrames.IsIntegral (h : GlobalFrames.series j P) ∧ constantCoeff (h : GlobalFrames.series j P) = 0 ∧
      ∀ b, ‖coeff (Finsupp.single b 1) (h : GlobalFrames.series j P) - (if b = a₀ then 1 else 0)‖ ≤
        ‖constantCoeff (τ a₀)‖ := by
  set π := constantCoeff (τ a₀) with hπdef
  have hp2 := hp.out.two_le
  have hτ := H.isAdmissible
  have hX : GlobalFrames.IsIntegral ((X a₀ : GlobalFrames.series j P) ^ (p - 1)) := isIntegral_X_pow a₀ (p - 1)
  have hcl := dist_iterate_le τ π hτ (norm_nonneg _) H.lt H.ne H.lt.le H.disp hX
  let xP : baseAlgebra j P := ⟨X a₀ ^ (p - 1), ⟨1, hX⟩⟩
  set A := (discrepancyFunction τ π)^[p - 1] ((X a₀ : GlobalFrames.series j P) ^ (p - 1))
  set g := (discrepancyFunction τ π)^[p - 2] ((X a₀ : GlobalFrames.series j P) ^ (p - 1))
  have hq : ((p - 1).factorial : P) ≠ 0 := (PrimeOrderData.isUnit_factor (A := P) (p := p) (by omega)).ne_zero
  have hq1 : ‖((p - 1).factorial : P)‖ = 1 := Displacement.norm_natCast_eq_one hq
  have hA0 : ‖constantCoeff A - ((p - 1).factorial : P)‖ ≤ ‖π‖ := by
    have := (hcl (p - 1)).2.2 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_sub, leadingTerm_const τ a₀ H.ne] at this
  have hAn : ‖constantCoeff A‖ = 1 := by
    have hlt : ‖constantCoeff A - ((p - 1).factorial : P)‖ < ‖((p - 1).factorial : P)‖ := by
      rw [hq1]; exact hA0.trans_lt H.lt
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
    rw [sub_add_cancel, max_eq_right hlt.le, hq1] at this; exact this
  obtain ⟨A', hA'i, hAA'⟩ := exists_integral_inv (hcl (p - 1)).1 hAn
  let Ab : baseAlgebra j P := H.support.D^[p - 1] xP
  have hAb : (Ab : GlobalFrames.series j P) = A := H.iterate_coe (p - 1) xP
  let A'b : baseAlgebra j P := ⟨A', ⟨1, hA'i⟩⟩
  have hinv : A'b * Ab = 1 := Subtype.ext (by
    show A' * (Ab : GlobalFrames.series j P) = 1; rw [hAb, mul_comm, hAA'])
  have hDAb : H.support.D Ab = 0 := by
    show H.support.D (H.support.D^[p - 1] xP) = 0
    rw [← Function.iterate_succ_apply' H.support.D, show (p - 1).succ = p by omega]; exact H.support.map_pow_char xP
  let h0 : baseAlgebra j P := H.support.D^[p - 2] xP * A'b
  have hDh0 : H.support.D h0 = 1 := by
    show H.support.D (H.support.D^[p - 2] xP * A'b) = 1
    rw [H.support.map_mul, H.support.map_of_isUnit hinv hDAb, mul_zero, zero_add, H.support.shift_of_map (H.support.map_of_isUnit hinv hDAb),
      ← Function.iterate_succ_apply' H.support.D, show (p - 2).succ = p - 1 by omega, mul_comm, hinv]
  have hh0 : (h0 : GlobalFrames.series j P) = g * A' := by
    show ((H.support.D^[p - 2] xP : baseAlgebra j P) : GlobalFrames.series j P) * A' = _
    rw [H.iterate_coe]
  refine ⟨h0 - algebraMap P (baseAlgebra j P) (constantCoeff (h0 : GlobalFrames.series j P)), ?_, ?_, ?_, fun b => ?_⟩
  · rw [H.support.map_sub, hDh0, H.map_const, sub_zero]
  · show GlobalFrames.IsIntegral ((h0 : GlobalFrames.series j P) - algebraMap P (GlobalFrames.series j P) _)
    rw [algebraMap_powerSeries, hh0, sub_eq_add_neg]
    have hgA : GlobalFrames.IsIntegral (g * A') := isIntegral_mul (hcl (p - 2)).1 hA'i
    refine isIntegral_add hgA (fun I => ?_)
    rw [map_neg, norm_neg]
    exact isIntegral_C ((norm_constantCoeff_le_of_isIntegral hgA)) I
  · show constantCoeff ((h0 : GlobalFrames.series j P) - algebraMap P (GlobalFrames.series j P) _) = 0
    rw [algebraMap_powerSeries, map_sub, constantCoeff_C, sub_self]
  · show ‖coeff (Finsupp.single b 1) ((h0 : GlobalFrames.series j P) - algebraMap P (GlobalFrames.series j P) _) - _‖ ≤ _
    rw [algebraMap_powerSeries, map_sub, coeff_C, if_neg (by simp), sub_zero, hh0, coeff_single_mul]
    set q : P := ((p - 1).factorial : P)
    have hα : constantCoeff A * constantCoeff A' = 1 := by rw [← map_mul, hAA', map_one]
    have hα0 : constantCoeff A ≠ 0 := by intro h; rw [h, norm_zero] at hAn; exact zero_ne_one hAn
    have hA'0 : constantCoeff A' = (constantCoeff A)⁻¹ := eq_inv_of_mul_eq_one_right hα
    have hy : ‖constantCoeff A' - q⁻¹‖ ≤ ‖π‖ := by
      rw [hA'0, inv_sub_inv hα0 hq, norm_div, norm_mul, hAn, hq1, one_mul, div_one, norm_sub_rev]
      exact hA0
    have hsc := sub_const_eq (p := p) τ a₀ H.ne hp2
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
    · refine norm_sub_mul_le hγb hy (norm_constantCoeff_le_of_isIntegral hA'i) ?_
      split_ifs
      · rw [hq1]
      · simp
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hA'i _)).trans hγ0

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
