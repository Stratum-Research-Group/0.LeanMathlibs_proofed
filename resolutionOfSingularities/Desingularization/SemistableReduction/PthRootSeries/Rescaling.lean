import Desingularization.SemistableReduction.PthRootSeries.LineCoeffBoundOfPolynomialSolution
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma subst_rescale {u : σ → PowerSeries P} (hu : ConstantCoeffsZero u) (c : P) (G : MvPowerSeries σ P) :
    subst (fun m => PowerSeries.rescale c (u m)) G = PowerSeries.rescale c (subst u G) := by
  have hz : ConstantCoeffsZero (fun m => PowerSeries.rescale c (u m)) := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hu m
  ext d
  rw [PowerSeries.coeff_rescale, coeff_subst_eq_sum_coeff_mul hz G d (multiIndicesDegreeLe σ d) subset_rfl,
    coeff_subst_eq_sum_coeff_mul hu G d (multiIndicesDegreeLe σ d) subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hmn : monomialOfFamily (fun m => PowerSeries.rescale c (u m)) I = PowerSeries.rescale c (monomialOfFamily u I) := by
    rw [monomialOfFamily_eq_prod_pow, monomialOfFamily_eq_prod_pow, map_prod]
    simp [map_pow]
  rw [hmn, PowerSeries.coeff_rescale]
  ring

lemma exists_rescale_norm_coeff_le_one_and_eq_one {f : PowerSeries P} (hf0 : PowerSeries.constantCoeff f = 0) (hf : CoeffTendstoZero f)
    (h1 : ∃ n, 1 ≤ ‖PowerSeries.coeff n f‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (∀ n, ‖PowerSeries.coeff n f‖ * s ^ n ≤ 1) ∧
      ∃ n, ‖PowerSeries.coeff n f‖ * s ^ n = 1 := by
  classical
  set A := (finite_setOf_le_norm_coeff hf one_pos).toFinset with hA
  obtain ⟨n1, hn1⟩ := h1
  have hn1A : n1 ∈ A := by simp [hA, hn1]
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, norm_zero] at hn
      linarith
    · exact h
  set y : ℕ → ℝ := fun n => (‖PowerSeries.coeff n f‖⁻¹) ^ ((n : ℝ)⁻¹) with hy
  obtain ⟨n0, hn0A, hmin⟩ := A.exists_min_image y ⟨n1, hn1A⟩
  have hge : ∀ n ∈ A, 1 ≤ ‖PowerSeries.coeff n f‖ := fun n hn => by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    exact hn
  have hyn : ∀ n ∈ A, y n ^ n = ‖PowerSeries.coeff n f‖⁻¹ := fun n hn =>
    Real.rpow_inv_natCast_pow (by positivity) (hpos n hn).ne'
  have hy0 : ∀ n ∈ A, 0 < y n := fun n hn =>
    Real.rpow_pos_of_pos (inv_pos.2 (by linarith [hge n hn])) _
  have hy1 : ∀ n ∈ A, y n ≤ 1 := fun n hn =>
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (hge n hn)) (by positivity)
  refine ⟨y n0, hy0 n0 hn0A, hy1 n0 hn0A, fun n => ?_, n0, ?_⟩
  · by_cases hn : n ∈ A
    · have h1 : y n0 ^ n ≤ y n ^ n := pow_le_pow_left₀ (hy0 n0 hn0A).le (hmin n hn) n
      rw [hyn n hn] at h1
      calc ‖PowerSeries.coeff n f‖ * y n0 ^ n
          ≤ ‖PowerSeries.coeff n f‖ * ‖PowerSeries.coeff n f‖⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ 1 := by rw [mul_inv_cancel₀ (by linarith [hge n hn])]
    · have hlt : ‖PowerSeries.coeff n f‖ < 1 := by
        by_contra h
        exact hn (by simp [hA]; linarith)
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (hy0 n0 hn0A).le (hy1 n0 hn0A))).trans hlt.le
  · rw [hyn n0 hn0A, mul_inv_cancel₀ (by linarith [hge n0 hn0A])]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
