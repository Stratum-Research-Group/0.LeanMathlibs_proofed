import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Truncation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E) (hu : IsOrthogonalBasis p u)

lemma constantCoeff_series (e : σ → ℕ) : constantCoeff (PowerIndex u e) = monomial u e := by
  simp [PowerIndex, monomial, map_prod, map_pow]

omit hu in
lemma norm_unit_le_one (hu : IsOrthogonalBasis p u) (m : σ) : ‖u m‖ ≤ 1 := (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma isTaylorSeries_truncation : IsTaylorSeries u (truncation u hu) := by
  refine ⟨fun x => ?_, fun m => ?_, fun x J => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, truncation_apply,
      coeff_taylor u hu x 0 0 (fun m => by simp [hp.out.pos]), coeff_translate]
    simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_series]
    exact (decomposition_unique u hu 0 x).symm
  · ext J
    rw [truncation_apply, coeff_taylor u hu _ J J.degree (level_lt J),
      coeff_eq_of_mk (translate_unit u hu _ m) J (level_lt J)]
  · rw [truncation_apply, coeff_taylor u hu x J J.degree (level_lt J), coeff_translate]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun I _ => ?_
    have h1 : ‖coeff J (PowerIndex u fun m => (I m : ℕ))‖ ≤ 1 :=
      coeffMap_prod _ _ (fun m _ => coeffMap_pow (coeffMap_C_mul_X (norm_unit_le_one u hu m) m) _) J
    have h2 := (eq_on_level hu J.degree).orth (decomposition u hu J.degree x) I
    rw [← decomposition_spec] at h2
    rw [norm_mul, norm_pow]
    calc ‖coeff J (PowerIndex u fun m => (I m : ℕ))‖ * ‖decomposition u hu J.degree x I‖ ^ p ^ (J.degree + 1)
        ≤ 1 * ‖x‖ := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = ‖x‖ := one_mul _

lemma coeff_eq_coeff_truncation_of_isTaylorSeries (T' : E →+* MvPowerSeries σ E) (h : IsTaylorSeries u T') (x : E) (J : σ →₀ ℕ) :
    coeff J (T' x) = coeff J (truncation u hu x) := by
  rw [truncation_apply, coeff_taylor u hu x J J.degree (level_lt J), coeff_translate]
  conv_lhs => rw [decomposition_unique u hu J.degree x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hT : T' (monomial u fun m => (I m : ℕ)) = PowerIndex u fun m => (I m : ℕ) := by
    simp [monomial, PowerIndex, map_prod, map_pow, h.gen]
  rw [map_mul, map_pow, hT, coeff_mul_pow_ringChar (J.degree + 1) _ _ J (level_lt J), h.const]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness
