import Desingularization.ReductionOrder.ReductionOrder
import Desingularization.ReductionOrder.DivXOfFirstVar
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.CompleteValuedFields.GaussField
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {S : Type*} [CommRing S] {j : ℕ} {τ : Type*}

lemma hasSubst_of_constantCoeff_eq_zero {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma subst_eq_C_add_sum_mul_subst_divXOfFirstVar {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0)
    (g : MvPowerSeries (Fin j) S) :
    subst a g = C (constantCoeff g) + ∑ m, a m * subst a (divXOfFirstVar m g) := by
  have hs := hasSubst_of_constantCoeff_eq_zero ha
  conv_lhs => rw [eq_C_add_sum_X_mul_divXOfFirstVar g]
  rw [← MvPowerSeries.substAlgHom_apply hs, map_add, map_sum]
  simp only [map_mul, substAlgHom_X]
  congr 1
  · have : (C (constantCoeff g) : MvPowerSeries (Fin j) S) = algebraMap S _ (constantCoeff g) := rfl
    rw [this, (MvPowerSeries.substAlgHom hs).commutes]
    rfl
  · simp only [MvPowerSeries.substAlgHom_apply hs]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0)
    (g : MvPowerSeries (Fin j) S) : constantCoeff (subst a g) = constantCoeff g := by
  rw [subst_eq_C_add_sum_mul_subst_divXOfFirstVar ha, map_add, map_sum, constantCoeff_C]
  simp [ha]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma norm_coeff_divXOfFirstVar_le {m : Fin j} {g : MvPowerSeries (Fin j) P} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ I, ‖coeff I g‖ ≤ c) (J : Fin j →₀ ℕ) : ‖coeff J (divXOfFirstVar m g)‖ ≤ c := by
  rw [coeff_divXOfFirstVar]; split_ifs
  · exact hg _
  · simpa using hc

lemma norm_coeff_divXOfFirstVar_lt_one {m : Fin j} {g : MvPowerSeries (Fin j) P}
    (hg : ∀ I, ‖coeff I g‖ < 1) (J : Fin j →₀ ℕ) : ‖coeff J (divXOfFirstVar m g)‖ < 1 := by
  rw [coeff_divXOfFirstVar]; split_ifs
  · exact hg _
  · simp

lemma norm_coeff_mul_le_one_of_constantCoeff_eq_zero {u s : PowerSeries P} (hu0 : PowerSeries.constantCoeff u = 0) (hu : HasIntegralCoeffs u)
    {n : ℕ} (hs : ∀ b, b < n → ‖PowerSeries.coeff b s‖ ≤ 1) : ‖PowerSeries.coeff n (u * s)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_one _ _ fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]; simp
  · rw [norm_mul]; exact mul_le_one₀ (hu _) (norm_nonneg _) (hs _ (by omega))

lemma norm_coeff_mul_lt_one_of_constantCoeff_eq_zero {u s : PowerSeries P} (hu0 : PowerSeries.constantCoeff u = 0) (hu : HasIntegralCoeffs u)
    {n : ℕ} (hs : ∀ b, b < n → ‖PowerSeries.coeff b s‖ < 1) : ‖PowerSeries.coeff n (u * s)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]; simp
  · rw [norm_mul]
    calc ‖PowerSeries.coeff i.1 u‖ * ‖PowerSeries.coeff i.2 s‖ ≤ 1 * ‖PowerSeries.coeff i.2 s‖ :=
          mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hs _ (by omega)

variable {U : Fin j → PowerSeries P}

lemma hasIntegralCoeffs_subst_of_norm_coeff_le_one (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0) (hU : ∀ m, HasIntegralCoeffs (U m))
    {g : MvPowerSeries (Fin j) P} (hg : ∀ I, ‖coeff I g‖ ≤ 1) : HasIntegralCoeffs (subst U g) := by
  have key : ∀ M, ∀ g : MvPowerSeries (Fin j) P, (∀ I, ‖coeff I g‖ ≤ 1) →
      ∀ n, n < M → ‖PowerSeries.coeff n (subst U g)‖ ≤ 1 := by
    intro M
    induction M with
    | zero => intro g _ n hn; omega
    | succ M ih =>
      intro g hg n hn
      rw [subst_eq_C_add_sum_mul_subst_divXOfFirstVar hU0, map_add, map_sum]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hasIntegralCoeffs_C_of_norm_le_one (hg 0) n
      · refine norm_sum_le_one _ _ fun m _ => norm_coeff_mul_le_one_of_constantCoeff_eq_zero (hU0 m) (hU m) fun b hb =>
          ih _ (norm_coeff_divXOfFirstVar_le zero_le_one hg) b (by omega)
  exact fun n => key (n + 1) g hg n (by omega)

lemma isCloseCoeffwise_subst_zero_of_norm_coeff_lt_one (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0) (hU : ∀ m, HasIntegralCoeffs (U m))
    {g : MvPowerSeries (Fin j) P} (hg : ∀ I, ‖coeff I g‖ < 1) : IsCloseCoeffwise (subst U g) 0 := by
  have key : ∀ M, ∀ g : MvPowerSeries (Fin j) P, (∀ I, ‖coeff I g‖ < 1) →
      ∀ n, n < M → ‖PowerSeries.coeff n (subst U g)‖ < 1 := by
    intro M
    induction M with
    | zero => intro g _ n hn; omega
    | succ M ih =>
      intro g hg n hn
      rw [subst_eq_C_add_sum_mul_subst_divXOfFirstVar hU0, map_add, map_sum]
      refine norm_add_lt_one ?_ ?_
      · have : (C (constantCoeff g) : PowerSeries P) = PowerSeries.C (constantCoeff g) := rfl
        rw [this, PowerSeries.coeff_C]; split_ifs
        · rw [← coeff_zero_eq_constantCoeff_apply]; exact hg 0
        · simp
      · refine norm_sum_lt_one _ _ fun m _ => norm_coeff_mul_lt_one_of_constantCoeff_eq_zero (hU0 m) (hU m) fun b hb =>
          ih _ (norm_coeff_divXOfFirstVar_lt_one hg) b (by omega)
  exact fun n => by rw [sub_zero]; exact key (n + 1) g hg n (by omega)

end

end Desingularization.NilpotentDerivations.OrderIdeals
