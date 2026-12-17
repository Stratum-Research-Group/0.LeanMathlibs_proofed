import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormBounds
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPowerSeries

theorem coeff_pderiv {R : Type*} [CommRing R] {j : ℕ} (m : Fin j) (F : MvPowerSeries (Fin j) R)
    (I : Fin j →₀ ℕ) : coeff I (pairing m F) = ((I m + 1 : ℕ) : R) * coeff (I + Finsupp.single m 1) F :=
  rfl

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

noncomputable def monomial (a : Fin j → K) (I : Fin j →₀ ℕ) : K := I.prod fun m e => a m ^ e

theorem eval_eq (a : Fin j → K) (F : MvPowerSeries (Fin j) K) :
    evalAt a F = ∑' I, coeff I F * monomial a I := rfl

theorem norm_monomial_le (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖monomial a I‖ ≤ 1 := by
  unfold monomial Finsupp.prod
  exact norm_prod_le_one _ _ fun m _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha m)

theorem summable_eval [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) : Summable fun I => coeff I F * monomial a I := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, norm_mul] at hI ⊢
  exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le a ha I))

theorem norm_eval_le {F : MvPowerSeries (Fin j) K} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ I, ‖coeff I F‖ ≤ C) (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) : ‖evalAt a F‖ ≤ C := by
  rw [eval_eq]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun I => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le a ha I)).trans (hF I)

theorem eval_sub [CompleteSpace K] {F G : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (hG : IsRestricted G) (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) :
    evalAt a (F - G) = evalAt a F - evalAt a G := by
  simp only [eval_eq, _root_.map_sub, sub_mul]
  exact (summable_eval hF a ha).tsum_sub (summable_eval hG a ha)

theorem norm_coeff_pderiv_le (m : Fin j) (F : MvPowerSeries (Fin j) K) (I : Fin j →₀ ℕ) :
    ‖coeff I (pairing m F)‖ ≤ ‖coeff (I + Finsupp.single m 1) F‖ := by
  rw [coeff_pderiv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

theorem isRestricted_pderiv {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F) (m : Fin j) :
    IsRestricted (pairing m F) := by
  intro ε hε
  refine ((hF ε hε).preimage (f := fun I => I + Finsupp.single m 1)
    (add_left_injective _).injOn).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hI ⊢
  exact hI.trans (norm_coeff_pderiv_le m F I)

end

section
variable {E K : Type*} [NormedField E] [NormedField K] [NormedAlgebra E K] {j : ℕ}

theorem norm_coeff_map (F : MvPowerSeries (Fin j) E) (I : Fin j →₀ ℕ) :
    ‖coeff I (MvPowerSeries.map (algebraMap E K) F)‖ = ‖coeff I F‖ := by
  rw [coeff_map, norm_algebraMap']

theorem isRestricted_map {F : MvPowerSeries (Fin j) E} (hF : IsRestricted F) :
    IsRestricted (MvPowerSeries.map (algebraMap E K) F) := by
  intro ε hε
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  rwa [norm_coeff_map] at hI

theorem pderiv_map (m : Fin j) (F : MvPowerSeries (Fin j) E) :
    pairing m (MvPowerSeries.map (algebraMap E K) F) = MvPowerSeries.map (algebraMap E K) (pairing m F) := by
  ext I
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_natCast]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
