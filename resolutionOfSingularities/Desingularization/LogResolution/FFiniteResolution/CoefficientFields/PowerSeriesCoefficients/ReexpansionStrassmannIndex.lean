import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RootOfUnityAverage
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation Desingularization.LogResolution.GoodCharts

theorem exists_reexpansion_isStrassmannIndex (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)
    (hΩ : ThickLocalUniformization.IsCompleteValuation w) (R R' : Subring Ω) (hRw : ∀ x : R, w (x : Ω) ≤ 1) (hchw : ∀ x : R', w (x : Ω) ≤ 1)
    (hRinv : ∀ y : R, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ R)
    (hinjR : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ k)
    (hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R', w (f : Ω) < ε → f ∈ (Ideal.span {x : R' | w (x : Ω) < 1}) ^ k)
    {r : ℕ} (bd : Fin r → Ω) (τ : AdicCompletionMembership.completionSubring w R hRw →+* PowerSeries Ω) (U' T1 a' ψ : Ω) (j : ℕ)
    (hr0 : 0 < w U') (hU1 : w U' < 1) (hT1mem : T1 ∈ R') (ha' : a' ∈ R) (hψ : ψ ≠ 0)
    (hτc : ∀ g, ExchangeSeries.CoeffsIn (adicCompletion w R') (τ g))
    (hτT : ∀ g : AdicCompletionMembership.completionSubring w R hRw, ValuationHasSum w (fun i => PowerSeries.coeff i (τ g) * U' ^ i) g)
    (hcont : ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : AdicCompletionMembership.completionSubring w R hRw, w (g : Ω) < η →
      ∀ i, w (PowerSeries.coeff i (τ g)) * w U' ^ i < ε)
    (hτM : ∀ g : AdicCompletionMembership.completionSubring w R hRw, IsMonomialInCompletion w R bd (g : Ω) → IsLastDominantIndex w (w U') (τ g) 0 (w (g : Ω)))
    (hGt : IsLastDominantIndex w (w U') (PowerSeries.C (T1 ^ p ^ j) - τ ⟨a', AdicCompletionMembership.mem_adicCompletion_of_mem w R ha'⟩) 1 (w (T1 ^ p ^ j - a')))
    (hs1 : w (T1 ^ p ^ j - a') < 1)
    (Ψζ : ℕ → Ω) (hΨζ : ∀ t, Ψζ t ∈ adicCompletion w R) (hψs : ValuationHasSum w (fun t => Ψζ t * T1 ^ t) ψ)
    (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω) (hψ0m : IsMonomialInCompletion w R bd ψ0)
    (hu : ∀ i, uu i ∈ adicCompletion w R) (hu0 : w (uu 0) = 1) (hu1 : ∀ i, 1 ≤ i → w (uu i) < 1)
    (hut : Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0))
    (hPc : ∀ k i, (Pk k).coeff i ∈ adicCompletion w R) (hdeg : ∀ k, (Pk k).natDegree < p ^ j) (hmon : (Pk K).Monic)
    (hval : ∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun i => Ψζ i * z ^ i) (ψ0 * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval z * (z ^ p ^ j - a') ^ k))
    (hn : ∀ k i, (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval a' = 0 ∨
      IsMonomialInCompletion w R bd ((Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval a'))
    (hgs : ∀ k z, w (z - T1) < 1 → ∀ i, w ((Pk k).coeff i) ≤ w ((Pk k).eval z)) :
    ∃ (Ψ' : ℕ → Ω) (k : ℕ), (∀ i, Ψ' i ∈ adicCompletion w R') ∧ ValuationHasSum w (fun i => Ψ' i * U' ^ i) ψ ∧
      IsStrassmannIndex w Ψ' (w U') k ∧ ∀ k' < k, w ((Pk k').eval T1) < 1 := by
  classical
  have hq0 : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  let H := AdicCompletionMembership.completionSubring w R hRw
  have hT1le : w T1 ≤ 1 := hchw ⟨T1, hT1mem⟩
  have hbddτ : ∀ x, IsCoeffBounded w (τ x) := fun x => isCoeffBounded_of_coeffsIn w R' hchw (hτc x)
  have hCm : ∀ x ∈ H, Polynomial.C x ∈ Polynomial.lifts H.subtype := fun x hx => Polynomial.C_mem_lifts H.subtype ⟨x, hx⟩
  have hψ0H : ψ0 ∈ H := by
    refine RootOfUnityAverage.mem_of_valuationHasSum_eq_mul_eval_monic w p H (fun x hx => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hRw hx)
      (fun f x hf hx => AdicExpansion.mem_adicCompletion_of_tendsto w R hinjR hf hx) (fun x hx h1 => ClosedBallIdeal.inv_mem_adicCompletion w hRinv hx h1)
      (fun i => Polynomial.C (Ψζ i) * Polynomial.X ^ i) (fun i => ?_) uu hu hu0 hu1
      (∑ k ∈ Finset.range (K + 1), Pk k * (Polynomial.X ^ p ^ j - Polynomial.C a') ^ k) ?_
      (RootOfUnityAverage.monic_sum_mul_X_pow_sub_C_pow _ K Pk _ hq0 hdeg hmon) ψ0 fun z hz => ?_
    · exact Subsemiring.mul_mem _ (hCm _ (hΨζ i)) (Polynomial.X_pow_mem_lifts _ _)
    · refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
        ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hPc k i⟩, rfl⟩) (Subsemiring.pow_mem _ ?_ k)
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      exact Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (hCm _ (H.neg_mem (AdicCompletionMembership.mem_adicCompletion_of_mem w R ha')))
    · obtain ⟨s, h1, h2⟩ := hval z hz
      refine ⟨s, h1, ?_⟩
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_sub] using h2
  obtain ⟨sU, hsU, hΨ⟩ := hval T1 hT1le
  have hψeq := ValuationSummation.valuationHasSum_unique w hψs hΨ
  let uH : ℕ → H := fun i => ⟨uu i, hu i⟩
  let ψ0H : H := ⟨ψ0, hψ0H⟩
  have hcu : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ m,
      w (PowerSeries.coeff m (τ (uH i))) * w U' ^ m < ε := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := hcont ε hε
    obtain ⟨N, hN⟩ := AdicExpansion.exists_lt_of_tendsto_zero hut hη
    exact ⟨N, fun i hi m => hη' (uH i) (hN i hi) m⟩
  have hTp : ∀ i, w T1 ^ i ≤ 1 := fun i => pow_le_one₀ zero_le hT1le
  have hex : ∀ m, ∃ x, ValuationHasSum w (fun i => PowerSeries.coeff m (τ (uH i)) * T1 ^ i) x := fun m =>
    WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hΩ (fun ε hε => by
      obtain ⟨N, hN⟩ := hcu (ε * w U' ^ m) (mul_pos hε (pow_pos hr0 m))
      refine ⟨N, fun i hi => ?_⟩
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hTp i))
        (lt_of_mul_lt_mul_right (hN i hi m) zero_le))
  choose Ut hUt using hex
  have hUtc : ∀ m, Ut m ∈ adicCompletion w R' := fun m =>
    AdicExpansion.mem_adicCompletion_of_tendsto w R' hinj (f := fun N => ∑ i ∈ Finset.range N, PowerSeries.coeff m (τ (uH i)) * T1 ^ i)
      (fun N => (AdicCompletionMembership.completionSubring w R' hchw).sum_mem (fun i _ =>
        (AdicCompletionMembership.completionSubring w R' hchw).mul_mem (hτc _ m)
          ((AdicCompletionMembership.completionSubring w R' hchw).pow_mem (AdicCompletionMembership.mem_adicCompletion_of_mem w R' hT1mem) i))) (hUt m)
  set Uh : PowerSeries Ω := PowerSeries.mk Ut with hUhdef
  have hUc : ExchangeSeries.CoeffsIn (adicCompletion w R') Uh := fun m => by rw [hUhdef, PowerSeries.coeff_mk]; exact hUtc m
  have hUb : IsCoeffBounded w Uh := isCoeffBounded_of_coeffsIn w R' hchw hUc
  have hUev : HasValueAt w U' Uh sU := by
    have hF' := valuationHasSum_rowSums_of_columnSums w (fun m i => PowerSeries.coeff m (τ (uH i)) * T1 ^ i * U' ^ m) ?_ (fun m => U' ^ m * Ut m)
      (fun m => ?_) (fun i => uu i * T1 ^ i) (fun i => ?_) hsU
    · show ValuationHasSum w (fun m => PowerSeries.coeff m Uh * U' ^ m) sU
      exact AdicExpansion.valuationHasSum_congr w (fun m => by rw [hUhdef, PowerSeries.coeff_mk, mul_comm]) hF'
    · intro ε hε
      obtain ⟨N1, hN1⟩ := hcu ε hε
      obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε hU1
      refine ⟨max N1 N2, fun m i h => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      have hc1 : w (PowerSeries.coeff m (τ (uH i))) ≤ 1 := hbddτ _ m
      rcases h with h | h
      · calc w (PowerSeries.coeff m (τ (uH i))) * w T1 ^ i * w U' ^ m ≤ 1 * 1 * w U' ^ m := by
              gcongr
              exact hTp i
          _ < ε := by
              rw [one_mul, one_mul]
              exact lt_of_le_of_lt (pow_le_pow_right_of_le_one' hU1.le (le_of_max_le_right h)) hN2
      · calc w (PowerSeries.coeff m (τ (uH i))) * w T1 ^ i * w U' ^ m ≤
              w (PowerSeries.coeff m (τ (uH i))) * 1 * w U' ^ m := by
              gcongr
              exact hTp i
          _ < ε := by rw [mul_one]; exact hN1 i (le_trans (le_max_left _ _) h) m
    · have := AdicExpansion.valuationHasSum_mul_left w (U' ^ m) (hUt m)
      exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) this
    · have := AdicExpansion.valuationHasSum_mul_left w (T1 ^ i) (hτT (uH i))
      have e : T1 ^ i * ((uH i : H) : Ω) = uu i * T1 ^ i := by rw [mul_comm]
      rw [e] at this
      exact AdicExpansion.valuationHasSum_congr w (fun m => by ring) this
  have hd : ∀ i, w (PowerSeries.coeff 0 (τ (uH i)) - uu i) ≤ w U' := fun i => by
    have hB : ∀ m, 1 ≤ m → w (PowerSeries.coeff m (τ (uH i)) * U' ^ m) ≤ w U' := fun m hm => by
      rw [map_mul, map_pow]
      calc w (PowerSeries.coeff m (τ (uH i))) * w U' ^ m ≤ 1 * w U' ^ m :=
            mul_le_mul_of_nonneg_right (hbddτ _ m) zero_le
        _ ≤ w U' := by rw [one_mul]; exact pow_le_of_le_one zero_le hU1.le (by omega)
    have := AdicExpansion.valuation_sub_partialSum_le w (hτT (uH i)) 1 hB
    rw [Finset.sum_range_one, pow_zero, mul_one, Valuation.map_sub_swap] at this
    exact this
  obtain ⟨N, hN⟩ := AdicExpansion.exists_lt_of_tendsto_zero hut (show (0 : ℝ≥0) < 1 / 2 by norm_num)
  set B : ℝ≥0 := max (max (w U') (1 / 2)) ((Finset.range (N + 1)).sup (fun i => if 1 ≤ i then w (uu i) else 0))
    with hBdef
  have hB1 : B < 1 := by
    refine max_lt (max_lt hU1 (by norm_num)) ?_
    refine (Finset.sup_lt_iff (by norm_num)).2 (fun i _ => ?_)
    split_ifs with h
    · exact hu1 i h
    · norm_num
  have hui : ∀ i, 1 ≤ i → w (uu i) ≤ B := fun i hi => by
    by_cases hiN : i ≤ N
    · refine le_trans ?_ (le_max_right _ _)
      have := Finset.le_sup (f := fun i => if 1 ≤ i then w (uu i) else 0) (Finset.mem_range.2 (Nat.lt_succ_of_le hiN))
      simpa [if_pos hi] using this
    · exact le_trans (hN i (by omega)).le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdi : ∀ i, 1 ≤ i → w (PowerSeries.coeff 0 (τ (uH i)) * T1 ^ i) ≤ B := fun i hi => by
    rw [map_mul, map_pow]
    refine le_trans (mul_le_of_le_one_right zero_le (hTp i)) ?_
    have e : PowerSeries.coeff 0 (τ (uH i)) = (PowerSeries.coeff 0 (τ (uH i)) - uu i) + uu i := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hd i).trans (le_trans (le_max_left _ _) (le_max_left _ _))) (hui i hi))
  have hd0 : w (PowerSeries.coeff 0 (τ (uH 0))) = 1 := by
    rw [← hu0]
    exact Valuation.map_eq_of_sub_lt w (by rw [hu0]; exact lt_of_le_of_lt (hd 0) hU1)
  have hU0 : w (Ut 0) = 1 := by
    have ht := AdicExpansion.valuation_sub_partialSum_le w (hUt 0) 1 hdi
    rw [Finset.sum_range_one, pow_zero, mul_one] at ht
    rw [← hd0]
    exact Valuation.map_eq_of_sub_lt w (by rw [hd0]; exact lt_of_le_of_lt ht hB1)
  have hUtop : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U') Uh 0 1 := by
    have hc : ∀ i, PowerSeries.coeff i Uh = Ut i := fun i => by rw [hUhdef, PowerSeries.coeff_mk]
    refine ⟨by rw [hc, pow_zero, mul_one, hU0], fun i => ?_, fun i hi => ?_⟩
    · rw [hc]; exact mul_le_one' (by rw [← hc]; exact hUb i) (pow_le_one₀ zero_le hU1.le)
    · rw [hc]
      calc w (Ut i) * w U' ^ i ≤ 1 * w U' ^ i := mul_le_mul_of_nonneg_right (by rw [← hc]; exact hUb i) zero_le
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hU1 (by omega)
  have hψT : IsLastDominantIndex w (w U') (τ ψ0H) 0 (w ψ0) := hτM ψ0H hψ0m
  set E := τ ψ0H * Uh with hEdef
  have hEc : ExchangeSeries.CoeffsIn (adicCompletion w R') E := ExchangeSeries.coeffsIn_mul R' (hτc _) hUc
  have hEt : IsLastDominantIndex w (w U') E 0 (w ψ0 * 1) := by
    have := LastDominantIndex.isLastDominantIndex_mul hr0 (LastDominantIndex.pos_of_isLastDominantIndex hψT) one_pos hψT hUtop
    simpa using this
  have hEv : HasValueAt w U' E (ψ0 * sU) := hasValueAt_mul hU1 (hbddτ _) hUb (hτT ψ0H) hUev
  have hEb : IsCoeffBounded w E := isCoeffBounded_of_coeffsIn w R' hchw hEc
  let a'H : H := ⟨a', AdicCompletionMembership.mem_adicCompletion_of_mem w R ha'⟩
  set G := PowerSeries.C (T1 ^ p ^ j) - τ a'H with hGdef
  have hG : PowerSeries.C (T1 ^ p ^ j) = τ a'H + G := by rw [hGdef]; ring
  have hGc : ExchangeSeries.CoeffsIn (adicCompletion w R') G := fun i => by
    rw [hGdef, map_sub]
    exact (AdicCompletionMembership.completionSubring w R' hchw).sub_mem (coeffsIn_C R' (R'.pow_mem hT1mem _) i) (hτc _ i)
  have hGb : IsCoeffBounded w G := isCoeffBounded_of_coeffsIn w R' hchw hGc
  have hGev : HasValueAt w U' G (T1 ^ p ^ j - a') := hasValueAt_sub (hasValueAt_C _ _) (hτT a'H)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq a' hq0
  have hβT : w (β - T1) < 1 := by
    refine lt_of_pow_lt_pow_left₀ (p ^ j) zero_le ?_
    rw [← map_pow, sub_pow_char_pow, hβ, one_pow, Valuation.map_sub_swap]; exact hs1
  have hPH : ∀ k, ((Pk k).coeffs : Set Ω) ⊆ H := fun k x hx => by
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hPc k m
  have hPHq : ∀ k, (((Pk k).map (iterateFrobenius Ω p j)).coeffs : Set Ω) ⊆ H := fun k x hx => by
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    rw [Polynomial.coeff_map, iterateFrobenius_def]
    exact H.pow_mem (hPc k m) _
  let PH : ℕ → Polynomial H := fun k => (Pk k).toSubring H (hPH k)
  let PHq : ℕ → Polynomial H := fun k => ((Pk k).map (iterateFrobenius Ω p j)).toSubring H (hPHq k)
  have hPHc : ∀ k m, (((PH k).coeff m : H) : Ω) = (Pk k).coeff m := fun k m => Polynomial.coeff_toSubring _ _ _
  have hPHmap : ∀ k, (PH k).map H.subtype = Pk k := fun k => Polynomial.map_toSubring _ _ _
  have hPHdeg : ∀ k, ((PH k).map τ).natDegree < p ^ j := fun k =>
    lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [Polynomial.natDegree_toSubring]; exact hdeg k)
  let A : ℕ → PowerSeries Ω := fun k => ((PH k).map τ).eval (PowerSeries.C T1)
  have hAsum : ∀ k, A k = ∑ m ∈ Finset.range (p ^ j), τ ((PH k).coeff m) * PowerSeries.C T1 ^ m := fun k => by
    show ((PH k).map τ).eval (PowerSeries.C T1) = _
    rw [Polynomial.eval_eq_sum_range' (hPHdeg k)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Polynomial.coeff_map]
  have hAc : ∀ k, ExchangeSeries.CoeffsIn (adicCompletion w R') (A k) := fun k => by
    rw [hAsum]
    refine ExchangeSeries.coeffsIn_sum R' _ _ (fun m _ => ExchangeSeries.coeffsIn_mul R' (hτc _) ?_)
    rw [← map_pow]; exact coeffsIn_C R' (R'.pow_mem hT1mem m)
  have hAb : ∀ k, IsCoeffBounded w (A k) := fun k => isCoeffBounded_of_coeffsIn w R' hchw (hAc k)
  have hAev : ∀ k, HasValueAt w U' (A k) ((Pk k).eval T1) := fun k => by
    rw [hAsum, Polynomial.eval_eq_sum_range' (n := p ^ j) (by
      rw [← hPHmap k, Polynomial.natDegree_map_eq_of_injective H.subtype_injective, Polynomial.natDegree_toSubring]
      exact hdeg k)]
    refine hasValueAt_sum _ _ _ (fun m _ => ?_)
    rw [← hPHc k m]
    exact hasValueAt_mul hU1 (hbddτ _) (isCoeffBounded_pow w (isCoeffBounded_C w hT1le) m) (hτT _) (hasValueAt_pow hU1 (isCoeffBounded_C w hT1le) (hasValueAt_C _ _) m)
  set s := w (T1 ^ p ^ j - a') with hs_def
  have hs : 0 < s := LastDominantIndex.pos_of_isLastDominantIndex hGt
  set v : ℕ → ℝ≥0 := fun i => w ((Pk i).eval β) * s ^ i with hv
  have hAT : ∀ k, (A k = 0 ∧ Pk k = 0) ∨ IsLastDominantIndex w (w U') (A k) 0 (w ((Pk k).eval β)) := fun k => by
    by_cases hPk : Pk k = 0
    · have hA0 : A k = 0 := by
        rw [hAsum]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        have : (PH k).coeff m = 0 := Subtype.ext (by rw [hPHc, hPk, Polynomial.coeff_zero]; rfl)
        rw [this, map_zero, zero_mul]
      exact Or.inl ⟨hA0, hPk⟩
    · have hfar : ∀ ρ : Ω, ((PH k).map H.subtype).eval ρ = 0 → s < w (ρ ^ p ^ j - a') := fun ρ hρ => by
        rw [hPHmap] at hρ
        have h1 : 1 ≤ w (ρ - T1) := not_lt.1 fun h => hPk (Polynomial.ext fun i => by
          have := hgs k ρ h i
          rw [hρ, map_zero, le_zero_iff, map_eq_zero] at this
          rw [this, Polynomial.coeff_zero])
        have h2 : s < w (ρ ^ p ^ j - T1 ^ p ^ j) := by
          rw [← sub_pow_char_pow, map_pow]; exact hs1.trans_le (one_le_pow₀ h1)
        rw [show ρ ^ p ^ j - a' = (ρ ^ p ^ j - T1 ^ p ^ j) + (T1 ^ p ^ j - a') by ring,
          Valuation.map_add_eq_of_lt_left w h2]
        exact h2
      have hPH0 : PH k ≠ 0 := fun h0 => hPk (by rw [← hPHmap k, h0, Polynomial.map_zero])
      have hq : ∀ m, ((PHq k).coeff m : Ω) = ((PH k).coeff m : Ω) ^ p ^ j := fun m => by
        rw [Polynomial.coeff_toSubring, hPHc, Polynomial.coeff_map, iterateFrobenius_def]
      have hmono : ∀ i, ((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i = 0 ∨
          Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U') (τ (((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i)) 0
            (w ((((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i : H) : Ω)) := fun i => by
        have hcoe : ((((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i : H) : Ω) =
            (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval a' := by
          show H.subtype _ = _
          rw [← Polynomial.coeff_map, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
            Polynomial.map_toSubring, ← Polynomial.taylor_coeff, Polynomial.taylor_apply]
          rfl
        rcases hn k i with h | h
        · left; exact Subtype.ext (by rw [hcoe, h]; rfl)
        · right; exact hτM _ (by rw [hcoe]; exact h)
      have htop := isLastDominantIndex_zero_eval_map w τ hbddτ hr0 hU1 j T1 hT1le a'H G hG hGt (PH k) (PHq k) hq hPH0 β hβ hfar hmono
      rw [hPHmap] at htop
      exact Or.inr htop
  have hT : ∀ i ≤ K, A i * G ^ i = 0 ∨ IsLastDominantIndex w (w U') (A i * G ^ i) i (v i) := fun i _ => by
    rcases hAT i with h | h
    · left; rw [h.1, zero_mul]
    · right
      have := LastDominantIndex.isLastDominantIndex_mul hr0 (LastDominantIndex.pos_of_isLastDominantIndex h) (pow_pos hs i) h (ExchangeSeries.isLastDominantIndex_pow_of_index_one hr0 hGt i)
      simpa using this
  have hsum : HasValueAt w U' (E * ∑ k ∈ Finset.range (K + 1), A k * G ^ k) ψ := by
    rw [hψeq]
    exact hasValueAt_mul hU1 hEb (isCoeffBounded_sum w _ _ (fun k _ => isCoeffBounded_mul w (hAb k) (isCoeffBounded_pow w hGb k))) hEv
      (hasValueAt_sum _ _ _ (fun k _ => hasValueAt_mul hU1 (hAb k) (isCoeffBounded_pow w hGb k) (hAev k) (hasValueAt_pow hU1 hGb hGev k)))
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.range (K + 1)) v ⟨0, by simp⟩
  let S := (Finset.range (K + 1)).filter fun i => v i = v k0
  have hS : S.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨hk0, rfl⟩⟩
  set k := S.max' hS with hkdef
  have hkS := Finset.mem_filter.1 (S.max'_mem hS)
  have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkS.1)
  have hle : ∀ i ≤ K, v i ≤ v k := fun i hi => (hmax i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans hkS.2.ge
  have hlt : ∀ i ≤ K, k < i → v i < v k := fun i hi hki => lt_of_le_of_ne (hle i hi) fun h =>
    absurd (S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), h.trans hkS.2⟩)) (not_le.2 hki)
  have hM : 0 < v k := by
    refine lt_of_lt_of_le ?_ (hle K le_rfl)
    rcases hAT K with h | h
    · exact absurd h.2 hmon.ne_zero
    · exact mul_pos (LastDominantIndex.pos_of_isLastDominantIndex h) (pow_pos hs K)
  have hTk : IsLastDominantIndex w (w U') (A k * G ^ k) k (v k) := by
    rcases hAT k with h | h
    · rw [hv] at hM; simp [h.2] at hM
    · have := LastDominantIndex.isLastDominantIndex_mul hr0 (LastDominantIndex.pos_of_isLastDominantIndex h) (pow_pos hs k) h (ExchangeSeries.isLastDominantIndex_pow_of_index_one hr0 hGt k)
      simpa using this
  set F := E * ∑ k ∈ Finset.range (K + 1), A k * G ^ k with hF_def
  have hFt : IsLastDominantIndex w (w U') F (0 + k) (w ψ0 * 1 * v k) := LastDominantIndex.isLastDominantIndex_mul hr0 (LastDominantIndex.pos_of_isLastDominantIndex hEt) hM hEt
    (ExchangeSeries.isLastDominantIndex_sum hr0 (fun i => A i * G ^ i) v K k hkK hTk hT hle hlt)
  rw [zero_add] at hFt
  have hFc : ExchangeSeries.CoeffsIn (adicCompletion w R') F := ExchangeSeries.coeffsIn_mul R' hEc (ExchangeSeries.coeffsIn_sum R' _ _ (fun i _ =>
    ExchangeSeries.coeffsIn_mul R' (hAc i) (ExchangeSeries.coeffsIn_pow R' hGc i)))
  have hPle : ∀ i m, w ((Pk i).coeff m) ≤ 1 := fun i m => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hRw (hPc i m)
  have hβ1 : w β ≤ 1 := by
    rw [show β = (β - T1) + T1 by ring]; exact (w.map_add _ _).trans (max_le hβT.le hT1le)
  have hev : ∀ i z, w z ≤ 1 → w ((Pk i).eval z) ≤ 1 := fun i z hz => by
    rw [Polynomial.eval_eq_sum_range]
    exact w.map_sum_le fun m _ => by rw [map_mul, map_pow]; exact mul_le_one' (hPle i m) (pow_le_one₀ zero_le hz)
  refine ⟨fun i => PowerSeries.coeff i F, k, fun i => hFc i, hsum, ?_, fun k' hk' => ?_⟩
  · have hmk : PowerSeries.mk (fun i => PowerSeries.coeff i F) = F := by ext i; simp
    refine isStrassmannIndex_of_isLastDominantIndex (γ := w ψ0 * 1 * v k) (by rw [hmk]; exact hFt) fun ε hε => ?_
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε hU1
    refine ⟨J, fun i hi => ?_⟩
    calc w (PowerSeries.coeff i F) * w U' ^ i ≤ 1 * w U' ^ J :=
          mul_le_mul' (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R' hchw (hFc i)) (pow_le_pow_of_le_one zero_le hU1.le hi)
      _ = w U' ^ J := one_mul _
      _ < ε := hJ
  · have hb : w ((Pk k').eval β) < 1 := by
      refine lt_of_le_of_ne (hev k' β hβ1) fun h => ?_
      have h1 := hle k' (hk'.le.trans hkK)
      simp only [hv, h, one_mul] at h1
      exact absurd (h1.trans (mul_le_of_le_one_left' (hev k β hβ1))) (not_le.2 (pow_lt_pow_right_of_lt_one₀ hs hs1 hk'))
    rw [Polynomial.eval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun m _ => ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hT1le)) ((hgs k' β hβT m).trans_lt hb)
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannIndex
