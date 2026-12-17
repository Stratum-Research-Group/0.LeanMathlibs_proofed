import Desingularization.LogResolution.IsometricExtensions.TaylorRingHomConstruction
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

universe u
namespace Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma constantCoeff_addXPow (e : σ → ℕ) : constantCoeff (addXPow u e) = monomial u e := by
  simp [addXPow, monomial, map_prod, map_pow]

omit hu in
lemma norm_le_one_of_isOrthonormalPBasis (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : σ) : ‖u m‖ ≤ 1 :=
  (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma isTaylorMap_taylorRingHom : IsTaylorMap u (taylorRingHom u hu) := by
  refine ⟨fun x => ?_, fun m => ?_, fun x J => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, taylorRingHom_apply,
      coeff_taylorCoeffs u hu x 0 0 (fun m => by simp [hp.out.pos]), coeff_taylorPolynomial]
    simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_addXPow]
    exact (eq_sum_monomial_mul_levelComponents_pow u hu 0 x).symm
  · ext J
    rw [taylorRingHom_apply, coeff_taylorCoeffs u hu _ J J.degree (lt_pow_degree_succ J),
      coeff_eq_of_mk_eq (mk_taylorPolynomial_pBasis u hu _ m) J (lt_pow_degree_succ J)]
  · rw [taylorRingHom_apply, coeff_taylorCoeffs u hu x J J.degree (lt_pow_degree_succ J), coeff_taylorPolynomial]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun I _ => ?_
    have h1 : ‖coeff J (addXPow u fun m => (I m : ℕ))‖ ≤ 1 :=
      coeffNormLeOne_prod _ _ (fun m _ => coeffNormLeOne_pow (coeffNormLeOne_C_add_X (norm_le_one_of_isOrthonormalPBasis u hu m) m) _) J
    have h2 := (isPowOrthonormalBasis_boxBasis_pow_succ hu J.degree).orth (levelComponents u hu J.degree x) I
    rw [← eq_sum_boxBasis_mul_levelComponents_pow] at h2
    rw [norm_mul, norm_pow]
    calc ‖coeff J (addXPow u fun m => (I m : ℕ))‖ * ‖levelComponents u hu J.degree x I‖ ^ p ^ (J.degree + 1)
        ≤ 1 * ‖x‖ := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = ‖x‖ := one_mul _

lemma coeff_eq_coeff_taylorRingHom_of_isTaylorMap (T' : E →+* MvPowerSeries σ E) (h : IsTaylorMap u T') (x : E) (J : σ →₀ ℕ) :
    coeff J (T' x) = coeff J (taylorRingHom u hu x) := by
  rw [taylorRingHom_apply, coeff_taylorCoeffs u hu x J J.degree (lt_pow_degree_succ J), coeff_taylorPolynomial]
  conv_lhs => rw [eq_sum_monomial_mul_levelComponents_pow u hu J.degree x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hT : T' (monomial u fun m => (I m : ℕ)) = addXPow u fun m => (I m : ℕ) := by
    simp [monomial, addXPow, map_prod, map_pow, h.gen]
  rw [map_mul, map_pow, hT, coeff_mul_pow_char_pow (J.degree + 1) _ _ J (lt_pow_degree_succ J), h.const]

end Desingularization.LogResolution.FiberSystems.TaylorLevelComponents
