import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArcNormEstimates
open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

noncomputable def derivativeOfF (h : K) (b b'' : P) (p : ℕ × ℕ) : P :=
  η (coeffMap θ p.1 (coeffMap θ p.2 h)) * b ^ p.1 * b'' ^ p.2

noncomputable def derivativeOfG (h : K) (b b'' : P) (p : ℕ × ℕ) : P :=
  ((p.1 + p.2).choose p.2 : P) * η (coeffMap θ (p.1 + p.2) h) * b ^ p.1 * b'' ^ p.2

theorem summable_diff_F [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsArc η φ Λ) (hc1 : c' ≤ 1)
    (hkey : ∀ g m, ‖η (coeffMap θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, NullRelation Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) : Summable (derivativeOfF η θ h b b'') := by
  classical
  have hΛ := harc.pos
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
  obtain ⟨L, hL⟩ := hnull h (ε / 2) (half_pos hε)
  have hM : ∀ l, ∃ M, ∀ m, M ≤ m →
      ‖PowerSeries.coeff m (PowerSeries.map (η : K →+* P) (θ (coeffMap θ l h)))‖ * Λ ^ m ≤
        ε / 2 / (Λ ^ l + 1) := fun l => hnull _ _ (by positivity)
  choose M hM using hM
  refine (((Finset.range L).biUnion fun l => (Finset.range (M l)) ×ˢ {l}).finite_toSet).subset ?_
  rintro ⟨m, l⟩ hp
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hp
  have hnorm : ‖derivativeOfF η θ h b b'' (m, l)‖ ≤
      ‖PowerSeries.coeff m (PowerSeries.map (η : K →+* P) (θ (coeffMap θ l h)))‖ * Λ ^ m * Λ ^ l := by
    rw [derivativeOfF, norm_mul, norm_mul, norm_pow, norm_pow, coeff_map_eta]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb m)
      (norm_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hb'' l) (by positivity) (by positivity)
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Finset.coe_product,
    Finset.coe_singleton, Set.mem_prod, Set.mem_singleton_iff, exists_prop]
  by_contra hcon
  push Not at hcon
  by_cases hlL : L ≤ l
  · have h1 := theta_spec v η φ Λ θ c' hη harc hc1 hkey (coeffMap θ l h) m
    have h2 := hL l hlL
    rw [coeff_map_eta, hη] at h2
    have : ‖derivativeOfF η θ h b b'' (m, l)‖ ≤ ε / 2 := by
      refine hnorm.trans ?_
      calc _ ≤ (v (coeffMap θ l h) : ℝ) * Λ ^ l :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ε / 2 := h2
    linarith
  · push Not at hlL
    have hmM : M l ≤ m := by
      by_contra hmM; push Not at hmM; exact absurd rfl (hcon l hlL hmM)
    have h3 := hM l m hmM
    have hpos : 0 < Λ ^ l + 1 := by positivity
    have : ‖derivativeOfF η θ h b b'' (m, l)‖ ≤ ε / 2 := by
      refine hnorm.trans ?_
      calc _ ≤ ε / 2 / (Λ ^ l + 1) * Λ ^ l := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ ε / 2 / (Λ ^ l + 1) * (Λ ^ l + 1) := mul_le_mul_of_nonneg_left (by linarith)
            (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ hpos.ne'
    linarith

theorem summable_diff_G [CompleteSpace P] (hΛ : 0 ≤ Λ) (hnull : ∀ g, NullRelation Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) : Summable (derivativeOfG η θ h b b'') := by
  classical
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
  obtain ⟨L, hL⟩ := hnull h (ε / 2) (half_pos hε)
  refine ((Finset.range L ×ˢ Finset.range L).finite_toSet).subset ?_
  rintro ⟨m, l⟩ hp
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hp
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  by_contra hcon
  have hml : L ≤ m + l := by omega
  have h2 := hL (m + l) hml
  rw [coeff_map_eta] at h2
  have : ‖derivativeOfG η θ h b b'' (m, l)‖ ≤ ε / 2 := by
    rw [derivativeOfG, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    refine le_trans ?_ h2
    rw [pow_add]
    have hc := IsUltrametricDist.norm_natCast_le_one P ((m + l).choose l)
    calc ‖((m + l).choose l : P)‖ * ‖η (coeffMap θ (m + l) h)‖ * ‖b‖ ^ m * ‖b''‖ ^ l
        ≤ 1 * ‖η (coeffMap θ (m + l) h)‖ * Λ ^ m * Λ ^ l := by
          have h1 : 0 ≤ Λ ^ m := pow_nonneg hΛ m
          have h2 : 0 ≤ Λ ^ l := pow_nonneg hΛ l
          gcongr
      _ = _ := by ring
  linarith

theorem tsum_diff_F [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsArc η φ Λ) (hc1 : c' ≤ 1)
    (hkey : ∀ g m, ‖η (coeffMap θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, NullRelation Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) :
    ∑' p, derivativeOfF η θ h b b'' p =
      ∑' l, eval (PowerSeries.map (η : K →+* P) (θ (coeffMap θ l h))) b * b'' ^ l := by
  have hs := summable_diff_F v η φ Λ θ c' hη harc hc1 hkey hnull h hb hb''
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  show ∑' p, (derivativeOfF η θ h b b'' ∘ Equiv.prodComm ℕ ℕ) p = _
  rw [((Equiv.prodComm ℕ ℕ).summable_iff.2 hs).tsum_prod' (fun l => ?_)]
  · congr 1; ext l
    rw [eval, ← tsum_mul_right]
    refine tsum_congr (fun m => ?_)
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, derivativeOfF, coeff_map_eta]
  · simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, derivativeOfF]
    refine ((summable_eval harc.pos.le (hnull (coeffMap θ l h)) hb).mul_right (b'' ^ l)).congr (fun m => ?_)
    rw [coeff_map_eta]

theorem tsum_diff_G [CompleteSpace P] (hΛ : 0 ≤ Λ) (hnull : ∀ g, NullRelation Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) :
    ∑' p, derivativeOfG η θ h b b'' p = eval (PowerSeries.map (η : K →+* P) (θ h)) (b + b'') := by
  have hs := summable_diff_G η Λ θ hΛ hnull h hb hb''
  rw [eval]
  have e : ∀ n, PowerSeries.coeff n (PowerSeries.map (η : K →+* P) (θ h)) * (b + b'') ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, derivativeOfG η θ h b b'' p := by
    intro n
    rw [coeff_map_eta, (Commute.all b b'').add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [derivativeOfG, hp, nsmul_eq_mul, ← hp, Nat.choose_symm_add]
    ring
  simp_rw [e]
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (derivativeOfG η θ h b b'')]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hs).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs
