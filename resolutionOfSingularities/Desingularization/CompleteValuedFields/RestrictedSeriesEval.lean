import Desingularization.CompleteValuedFields.NormIntegralElements

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

theorem coeff_formalPartialDeriv {R : Type*} [CommRing R] {j : ℕ} (m : Fin j) (F : MvPowerSeries (Fin j) R)
    (I : Fin j →₀ ℕ) : coeff I (formalPartialDeriv m F) = ((I m + 1 : ℕ) : R) * coeff (I + Finsupp.single m 1) F :=
  rfl

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

noncomputable def monomialEval (a : Fin j → K) (I : Fin j →₀ ℕ) : K := I.prod fun m e => a m ^ e

theorem evalTsum_eq_tsum (a : Fin j → K) (F : MvPowerSeries (Fin j) K) :
    evalTsum a F = ∑' I, coeff I F * monomialEval a I := rfl

theorem norm_monomialEval_le_one (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖monomialEval a I‖ ≤ 1 := by
  unfold monomialEval Finsupp.prod
  exact norm_prod_le_one _ _ fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha m)

theorem summable_coeff_mul_monomialEval [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) : Summable fun I => coeff I F * monomialEval a I := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, norm_mul] at hI ⊢
  exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one a ha I))

theorem norm_evalTsum_le {F : MvPowerSeries (Fin j) K} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ I, ‖coeff I F‖ ≤ C) (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) : ‖evalTsum a F‖ ≤ C := by
  rw [evalTsum_eq_tsum]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun I => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one a ha I)).trans (hF I)

theorem evalTsum_sub [CompleteSpace K] {F G : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (hG : IsRestricted G) (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) :
    evalTsum a (F - G) = evalTsum a F - evalTsum a G := by
  simp only [evalTsum_eq_tsum, map_sub, sub_mul]
  exact (summable_coeff_mul_monomialEval hF a ha).tsum_sub (summable_coeff_mul_monomialEval hG a ha)

theorem norm_coeff_formalPartialDeriv_le (m : Fin j) (F : MvPowerSeries (Fin j) K) (I : Fin j →₀ ℕ) :
    ‖coeff I (formalPartialDeriv m F)‖ ≤ ‖coeff (I + Finsupp.single m 1) F‖ := by
  rw [coeff_formalPartialDeriv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

theorem isRestricted_formalPartialDeriv {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F) (m : Fin j) :
    IsRestricted (formalPartialDeriv m F) := by
  intro ε hε
  refine ((hF ε hε).preimage (f := fun I => I + Finsupp.single m 1)
    (add_left_injective _).injOn).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hI ⊢
  exact hI.trans (norm_coeff_formalPartialDeriv_le m F I)

end

section
variable {E K : Type*} [NormedField E] [NormedField K] [NormedAlgebra E K] {j : ℕ}

theorem norm_coeff_map_algebraMap (F : MvPowerSeries (Fin j) E) (I : Fin j →₀ ℕ) :
    ‖coeff I (MvPowerSeries.map (algebraMap E K) F)‖ = ‖coeff I F‖ := by
  rw [coeff_map, norm_algebraMap']

theorem isRestricted_map {F : MvPowerSeries (Fin j) E} (hF : IsRestricted F) :
    IsRestricted (MvPowerSeries.map (algebraMap E K) F) := by
  intro ε hε
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  rwa [norm_coeff_map_algebraMap] at hI

theorem formalPartialDeriv_map (m : Fin j) (F : MvPowerSeries (Fin j) E) :
    formalPartialDeriv m (MvPowerSeries.map (algebraMap E K) F) = MvPowerSeries.map (algebraMap E K) (formalPartialDeriv m F) := by
  ext I
  rw [coeff_map, coeff_formalPartialDeriv, coeff_formalPartialDeriv, coeff_map, map_mul, map_natCast]

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
