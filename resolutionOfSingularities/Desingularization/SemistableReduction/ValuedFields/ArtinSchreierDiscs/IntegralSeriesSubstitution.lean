import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PolynomialOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.HenselPoint
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GlobalFrames
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {S : Type*} [CommRing S] {j : ℕ} {τ : Type*}

lemma hasSubst_C {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma subst_decomposition {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0)
    (g : MvPowerSeries (Fin j) S) :
    subst a g = C (constantCoeff g) + ∑ m, a m * subst a (henselPoint m g) := by
  have hs := hasSubst_C ha
  conv_lhs => rw [exists_decomposition g]
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_mul, substAlgHom_X]
  congr 1
  · have : (C (constantCoeff g) : MvPowerSeries (Fin j) S) = algebraMap S _ (constantCoeff g) := rfl
    rw [this, (substAlgHom hs).commutes]
    rfl
  · simp only [substAlgHom_apply hs]

lemma constantCoeff_subst {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0)
    (g : MvPowerSeries (Fin j) S) : constantCoeff (subst a g) = constantCoeff g := by
  rw [subst_decomposition ha, map_add, map_sum, constantCoeff_C]
  simp [ha]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma coeff_pow_norm_le {m : Fin j} {g : MvPowerSeries (Fin j) P} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ I, ‖coeff I g‖ ≤ c) (J : Fin j →₀ ℕ) : ‖coeff J (henselPoint m g)‖ ≤ c := by
  rw [coeff_pow_eq]
  split_ifs
  · exact hg _
  · simpa using hc

lemma coeff_pow_norm_lt {m : Fin j} {g : MvPowerSeries (Fin j) P}
    (hg : ∀ I, ‖coeff I g‖ < 1) (J : Fin j →₀ ℕ) : ‖coeff J (henselPoint m g)‖ < 1 := by
  rw [coeff_pow_eq]
  split_ifs
  · exact hg _
  · simp

lemma norm_coeff_mul_le_one {u s : PowerSeries P} (hu0 : PowerSeries.constantCoeff u = 0) (hu : IsIntegralPolynomial u)
    {n : ℕ} (hs : ∀ b, b < n → ‖PowerSeries.coeff b s‖ ≤ 1) : ‖PowerSeries.coeff n (u * s)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_one _ _ fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]
    simp
  · rw [norm_mul]
    exact mul_le_one₀ (hu _) (norm_nonneg _) (hs _ (by omega))

lemma norm_coeff_mul_lt_one {u s : PowerSeries P} (hu0 : PowerSeries.constantCoeff u = 0) (hu : IsIntegralPolynomial u)
    {n : ℕ} (hs : ∀ b, b < n → ‖PowerSeries.coeff b s‖ < 1) : ‖PowerSeries.coeff n (u * s)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt _ _ fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]
    simp
  · rw [norm_mul]
    calc ‖PowerSeries.coeff i.1 u‖ * ‖PowerSeries.coeff i.2 s‖ ≤ 1 * ‖PowerSeries.coeff i.2 s‖ :=
          mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
      _ < 1 := by
          rw [one_mul]
          exact hs _ (by omega)

variable {U : Fin j → PowerSeries P}

lemma isIntegralSeries_subst (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0) (hU : ∀ m, IsIntegralPolynomial (U m))
    {g : MvPowerSeries (Fin j) P} (hg : ∀ I, ‖coeff I g‖ ≤ 1) : IsIntegralPolynomial (subst U g) := by
  have key : ∀ M, ∀ g : MvPowerSeries (Fin j) P, (∀ I, ‖coeff I g‖ ≤ 1) →
      ∀ n, n < M → ‖PowerSeries.coeff n (subst U g)‖ ≤ 1 := by
    intro M
    induction M with
    | zero => intro g _ n hn; omega
    | succ M ih =>
      intro g hg n hn
      rw [subst_decomposition hU0, map_add, map_sum]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact isIntegralSeries_C (hg 0) n
      · refine norm_sum_le_one _ _ fun m _ => norm_coeff_mul_le_one (hU0 m) (hU m) fun b hb =>
          ih _ (coeff_pow_norm_le zero_le_one hg) b (by omega)
  exact fun n => key (n + 1) g hg n (by omega)

lemma rel_subst_zero (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0) (hU : ∀ m, IsIntegralPolynomial (U m))
    {g : MvPowerSeries (Fin j) P} (hg : ∀ I, ‖coeff I g‖ < 1) : normalizedRadius (subst U g) 0 := by
  have key : ∀ M, ∀ g : MvPowerSeries (Fin j) P, (∀ I, ‖coeff I g‖ < 1) →
      ∀ n, n < M → ‖PowerSeries.coeff n (subst U g)‖ < 1 := by
    intro M
    induction M with
    | zero => intro g _ n hn; omega
    | succ M ih =>
      intro g hg n hn
      rw [subst_decomposition hU0, map_add, map_sum]
      refine norm_add_lt ?_ ?_
      · have : (C (constantCoeff g) : PowerSeries P) = PowerSeries.C (constantCoeff g) := rfl
        rw [this, PowerSeries.coeff_C]
        split_ifs
        · rw [← coeff_zero_eq_constantCoeff_apply]
          exact hg 0
        · simp
      · refine norm_sum_lt _ _ fun m _ => norm_coeff_mul_lt_one (hU0 m) (hU m) fun b hb =>
          ih _ (coeff_pow_norm_lt hg) b (by omega)
  exact fun n => by
    rw [sub_zero]
    exact key (n + 1) g hg n (by omega)

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
