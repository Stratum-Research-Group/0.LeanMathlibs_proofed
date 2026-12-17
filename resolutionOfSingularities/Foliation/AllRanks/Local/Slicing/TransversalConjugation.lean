import Foliation.AllRanks.Local.Slicing.SliceFlatDerivations

universe u v w

set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open MvPowerSeries CodimOne.Local

section Gen

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K] {σ : Type w} [Fintype σ]

theorem adicSeriesSum_add (a b : ℕ → MvPowerSeries σ K) : adicSeriesSum (fun j => a j + b j) = adicSeriesSum a + adicSeriesSum b := by
  refine MvPowerSeries.ext fun n => ?_
  rw [map_add, coeff_adicSeriesSum, coeff_adicSeriesSum, coeff_adicSeriesSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add]

theorem adicSeriesSum_smul (c : k) (a : ℕ → MvPowerSeries σ K) : adicSeriesSum (fun j => c • a j) = c • adicSeriesSum a := by
  refine MvPowerSeries.ext fun n => ?_
  have hcs : ∀ g : MvPowerSeries σ K, coeff n (c • g) = algebraMap k K c * coeff n g := fun g => by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, coeff_C_mul]
  rw [coeff_adicSeriesSum, hcs, coeff_adicSeriesSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcs]

variable (Vh W : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (t : MvPowerSeries σ K)

noncomputable def iteratedAdTransversal (j : ℕ) : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) := (fun X => ⁅Vh, X⁆)^[j] W

noncomputable def negPowDivFactorialSeries (j : ℕ) : MvPowerSeries σ K := C ((Nat.factorial j : K)⁻¹) * (-t) ^ j

theorem negPowDivFactorialSeries_mem_pow (ht : t ∈ varsIdeal σ K) (j : ℕ) : negPowDivFactorialSeries t j ∈ varsIdeal σ K ^ j :=
  Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (neg_mem ht) j)

noncomputable def conjugatedDerivationFun (f : MvPowerSeries σ K) : MvPowerSeries σ K := adicSeriesSum (fun j => negPowDivFactorialSeries t j * iteratedAdTransversal Vh W j f)

theorem negPowDivFactorialSeries_mul_iteratedAdTransversal_mem_pow (ht : t ∈ varsIdeal σ K) (f : MvPowerSeries σ K) (j : ℕ) : negPowDivFactorialSeries t j * iteratedAdTransversal Vh W j f ∈ varsIdeal σ K ^ j :=
  Ideal.mul_mem_right _ _ (negPowDivFactorialSeries_mem_pow t ht j)

noncomputable def conjugatedDerivation (ht : t ∈ varsIdeal σ K) : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  Derivation.mk'
    { toFun := conjugatedDerivationFun Vh W t
      map_add' := fun f g => by
        unfold conjugatedDerivationFun
        rw [← adicSeriesSum_add]
        congr 1
        funext j
        rw [map_add, _root_.mul_add]
      map_smul' := fun c f => by
        unfold conjugatedDerivationFun
        rw [RingHom.id_apply, ← adicSeriesSum_smul]
        congr 1
        funext j
        rw [Derivation.map_smul, mul_smul_comm] }
    (fun f g => by
      show conjugatedDerivationFun Vh W t (f * g) = f • conjugatedDerivationFun Vh W t g + g • conjugatedDerivationFun Vh W t f
      unfold conjugatedDerivationFun
      rw [smul_eq_mul, smul_eq_mul, ← adicSeriesSum_mul_left f _ (negPowDivFactorialSeries_mul_iteratedAdTransversal_mem_pow Vh W t ht g),
        ← adicSeriesSum_mul_left g _ (negPowDivFactorialSeries_mul_iteratedAdTransversal_mem_pow Vh W t ht f), ← adicSeriesSum_add]
      congr 1
      funext j
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring)

theorem conjugatedDerivation_apply (ht : t ∈ varsIdeal σ K) (f : MvPowerSeries σ K) :
    conjugatedDerivation Vh W t ht f = adicSeriesSum (fun j => negPowDivFactorialSeries t j * iteratedAdTransversal Vh W j f) := rfl

theorem iteratedAdTransversal_of_mem_ker {h : MvPowerSeries σ K} (hh : Vh h = 0) : ∀ j, iteratedAdTransversal Vh W j h = (⇑Vh)^[j] (W h) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    show ((fun X => ⁅Vh, X⁆)^[j + 1] W) h = _
    rw [Function.iterate_succ_apply', Derivation.commutator_apply, hh, map_zero, sub_zero,
      Function.iterate_succ_apply']
    exact congrArg Vh ih

theorem conjugatedDerivation_of_mem_ker (ht : t ∈ varsIdeal σ K) {h : MvPowerSeries σ K} (hh : Vh h = 0) :
    conjugatedDerivation Vh W t ht h = adicSeriesSum (fun j => negPowDivFactorialSeries t j * (⇑Vh)^[j] (W h)) := by
  rw [conjugatedDerivation_apply]
  congr 1
  funext j
  rw [iteratedAdTransversal_of_mem_ker Vh W hh]

end Gen

section Chart

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth)

theorem completionFlow_eq_adicSeriesSum (g : ChartCompletion P.chart) : completionFlow Vh uth g = adicSeriesSum (fun j => negPowDivFactorialSeries uth j * (⇑Vh)^[j] g) := by
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_adicSeriesSum]
  change (∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1),
    ((Nat.factorial j : P.chart.κ))⁻¹ * MvPowerSeries.coeff m ((-uth) ^ j * (⇑Vh)^[j] g)) = _
  rw [finsupp_sum_id_eq_degree]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [negPowDivFactorialSeries, _root_.mul_assoc, MvPowerSeries.coeff_C_mul]

include hP hc hVh hu in
theorem completedSliceCoord_mem_varsIdeal : uth ∈ varsIdeal (ChartVars P.chart) P.chart.κ := by
  have := completion_image_ut_mem_varsIdeal P hP hc hu
  exact this

include hP hc hVh hu in

theorem conjugatedDerivation_completionFlow (W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (hW : W uth = 0) (f : ChartCompletion P.chart) :
    conjugatedDerivation Vh W uth (completedSliceCoord_mem_varsIdeal P hP hc hVh hu) (completionFlow Vh uth f) = completionFlow Vh uth (W f) := by
  obtain ⟨-, -, hVΦ, hsub, -, -, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  rw [conjugatedDerivation_of_mem_ker Vh W uth _ (hVΦ f), ← completionFlow_eq_adicSeriesSum]
  apply completionFlow_eq_of_sub_mem_span P hP hc hVh hu
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (hsub f)
  rw [← map_sub, ← hg, Derivation.leibniz, hW, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self uth)

end Chart

end Foliation.AllRanks.Local.Slicing
