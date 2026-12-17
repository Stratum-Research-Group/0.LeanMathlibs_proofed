import Desingularization.LogResolution.ContractionFlows.BoundedDegreePolynomial
open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def divisionQuotient (F : Polynomial P) (u : PowerSeries P) (a : ℕ) : PowerSeries P :=
  PowerSeries.mk fun j => ∑' n, PowerSeries.coeff n u * (powModCoeff F n a).coeff j

lemma coeff_divisionQuotient (F : Polynomial P) (u : PowerSeries P) (a j : ℕ) :
    PowerSeries.coeff j (divisionQuotient F u a) = ∑' n, PowerSeries.coeff n u * (powModCoeff F n a).coeff j :=
  PowerSeries.coeff_mk _ _

variable {F : Polynomial P} (hqb : ∀ n a, CoeffNormLeOneDegreeLe n (powModCoeff F n a))
include hqb

lemma norm_coeff_divisionQuotient_le {u : PowerSeries P} {θ : ℝ} (hθ : 0 ≤ θ) (hu : ∀ n, ‖PowerSeries.coeff n u‖ ≤ θ)
    (a j : ℕ) : ‖PowerSeries.coeff j (divisionQuotient F u a)‖ ≤ θ := by
  rw [coeff_divisionQuotient]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hθ fun n => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hqb n a j).1).trans (hu n)

lemma coeffTendstoZero_divisionQuotient {u : PowerSeries P} (hu : CoeffTendstoZero u) (a : ℕ) : CoeffTendstoZero (divisionQuotient F u a) := by
  rw [CoeffTendstoZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hu.eventually (ge_mem_nhds (half_pos hε)))
  refine ⟨N0, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), coeff_divisionQuotient]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (half_pos hε).le fun n => ?_) (half_lt_self hε)
  by_cases hn : n < j
  · rw [(hqb n a j).2 hn, mul_zero, norm_zero]
    exact (half_pos hε).le
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hqb n a j).1).trans (hN0 n (by omega))

lemma evalPowerSeries_divisionQuotient {u : PowerSeries P} (hu : CoeffTendstoZero u) {b : P} (hb : ‖b‖ ≤ 1) (a : ℕ) :
    evalPowerSeries b (divisionQuotient F u a) = ∑' n, PowerSeries.coeff n u * (powModCoeff F n a).eval b := by
  set h : ℕ → ℕ → P := fun n j => PowerSeries.coeff n u * (powModCoeff F n a).coeff j * b ^ j with hh
  have e1 : evalPowerSeries b (divisionQuotient F u a) = ∑' j, ∑' n, h n j := by
    rw [evalPowerSeries]
    refine tsum_congr fun j => ?_
    rw [coeff_divisionQuotient, ← tsum_mul_right]
  have e2 : ∀ n, ∑' j, h n j = PowerSeries.coeff n u * (powModCoeff F n a).eval b := by
    intro n
    have hdeg : (powModCoeff F n a).natDegree < n + 1 := by
      rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact (hqb n a j).2 (by exact_mod_cast hj)
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum, tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun j _ => by rw [hh]; ring
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [hh]
      simp only
      rw [(hqb n a j).2 (by omega), mul_zero, zero_mul]
  rw [e1, tsum_comm_of_finite_setOf_le_norm h, tsum_congr e2]
  intro ε hε
  refine Set.Finite.subset (Set.Finite.biUnion (finite_setOf_le_norm_coeff_of_coeffTendstoZero hu hε) fun n _ =>
    (Set.finite_singleton n).prod (Set.finite_Iic n)) ?_
  rintro ⟨n, j⟩ hx
  simp only [Set.mem_ofPred_eq] at hx
  have hq : (powModCoeff F n a).coeff j ≠ 0 := by
    intro h0
    rw [hh] at hx
    simp only [h0, mul_zero, zero_mul, norm_zero] at hx
    linarith
  have hjn : j ≤ n := by
    by_contra hc
    exact hq ((hqb n a j).2 (by omega))
  have hun : ε ≤ ‖PowerSeries.coeff n u‖ := by
    refine hx.trans ?_
    rw [hh]
    simp only [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff n u‖ * ‖(powModCoeff F n a).coeff j‖ * ‖b‖ ^ j
        ≤ ‖PowerSeries.coeff n u‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hqb n a j).1
          (norm_nonneg _)) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) (by positivity)
      _ = ‖PowerSeries.coeff n u‖ := by ring
  exact Set.mem_biUnion (x := n) hun ⟨rfl, hjn⟩

lemma evalPowerSeries_eq_sum_divisionQuotient {e' : ℕ} (he : F.natDegree = e' + 1) {u : PowerSeries P} (hu : CoeffTendstoZero u) {t : P}
    (ht : ‖t‖ ≤ 1) (hFt : ‖F.eval t‖ ≤ 1) :
    evalPowerSeries t u = ∑ a ∈ Finset.range (e' + 1), evalPowerSeries (F.eval t) (divisionQuotient F u a) * t ^ a := by
  have e1 : evalPowerSeries t u = ∑' n, ∑ a ∈ Finset.range (e' + 1),
      PowerSeries.coeff n u * (powModCoeff F n a).eval (F.eval t) * t ^ a := by
    rw [evalPowerSeries]
    refine tsum_congr fun n => ?_
    rw [pow_eq_sum_eval_powModCoeff_mul_pow F he n t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalPowerSeries_divisionQuotient hqb hu hFt, tsum_mul_right]
  · intro a _
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (finite_setOf_le_norm_coeff_of_coeffTendstoZero hu hε).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, norm_mul, norm_pow] at hn ⊢
    refine hn.trans ?_
    calc ‖PowerSeries.coeff n u‖ * ‖(powModCoeff F n a).eval (F.eval t)‖ * ‖t‖ ^ a
        ≤ ‖PowerSeries.coeff n u‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          (norm_eval_le_one_of_coeffNormLeOneDegreeLe (hqb n a) hFt) (norm_nonneg _)) (pow_le_one₀ (norm_nonneg _) ht)
          (by positivity) (by positivity)
      _ = ‖PowerSeries.coeff n u‖ := by ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
