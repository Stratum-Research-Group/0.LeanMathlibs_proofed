import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SmoothModels.GaussNormBound
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CoefficientCount
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.DescentAndExpansion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
open Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness Desingularization.SemistableReduction.RegularModels.ChartExpansion.LeadingTermCount Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem pi_bound_on_line (hT : HighestTermValue Ω w) {T : Ω} {s : ℝ≥0} (hs : 0 < s) (P : Polynomial Ω) (hP : P ≠ 0)
    (hno : ∀ τ, P.eval τ = 0 → ¬ w (T - τ) ≤ s) :
    HighestTerm w s ((taylor T P : Polynomial Ω) : PowerSeries Ω) 0 (w (P.eval T)) := by
  classical
  have hne : taylor T P ≠ 0 := by rwa [Ne, taylor_eq_zero]
  obtain ⟨n, γ, hγ, htop⟩ := (hT s hs).2.2.2.2.1 (taylor T P) hne
  have hc := ((hT s hs).2.2.2.2.2.1 _ _ _ htop).2
  have h0 : count (taylor T P) (fun τ => w τ ≤ s) = 0 := by
    unfold count
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz hzs
    have h1 : P.eval (z + T) = 0 := by
      rw [← taylor_eval]; exact (mem_roots hne).1 hz
    refine hno _ h1 ?_
    have : T - (z + T) = -z := by ring
    rw [this, Valuation.map_neg]; exact hzs
  rw [h0] at hc
  subst hc
  have h1 := htop.1
  rw [pow_zero, mul_one, Polynomial.coeff_coe, taylor_coeff_zero] at h1
  rw [h1]; exact htop

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem pi_bound_at_theta {R : Subalgebra (LocalUniformization.valuationRing k w) Ω} (Θ : R →ₐ[LocalUniformization.valuationRing k w] PowerSeries Ω) {T : Ω} (hT1 : w T ≤ 1)
    {r κ : ℝ≥0} (hr0 : 0 < r) (hrκ : r < κ) (hκ1 : κ ≤ 1) (P : Polynomial R)
    (hπ : 0 < w ((P.map R.val.toRingHom).eval T))
    (hG : ∀ i, w ((P.coeff i : R) : Ω) * κ ≤ w ((P.map R.val.toRingHom).eval T))
    (hΘ : ∀ i, P.coeff i ≠ 0 → w (PowerSeries.coeff 0 (Θ (P.coeff i)) - ((P.coeff i : R) : Ω)) ≤ r * w ((P.coeff i : R) : Ω) ∧
      ∀ n, w (PowerSeries.coeff n (Θ (P.coeff i))) ≤ w ((P.coeff i : R) : Ω)) :
    HighestTerm w r (P.eval₂ Θ.toRingHom (PowerSeries.C T)) 0 (w ((P.map R.val.toRingHom).eval T)) := by
  set π := w ((P.map R.val.toRingHom).eval T) with hπdef
  have hr1 : r ≤ 1 := hrκ.le.trans hκ1
  have hco : ∀ n, PowerSeries.coeff n (P.eval₂ Θ.toRingHom (PowerSeries.C T)) =
      ∑ i ∈ Finset.range (P.natDegree + 1), PowerSeries.coeff n (Θ (P.coeff i)) * T ^ i := by
    intro n
    rw [eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, PowerSeries.coeff_mul_C]; rfl
  have hev : (P.map R.val.toRingHom).eval T = ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : R) : Ω) * T ^ i := by
    rw [eval_map, eval₂_eq_sum_range]; rfl
  have hTi : ∀ i : ℕ, w T ^ i ≤ 1 := fun i => pow_le_one₀ zero_le hT1
  have key : ∀ i, w ((P.coeff i : R) : Ω) * r < π := by
    intro i
    by_cases h0 : ((P.coeff i : R) : Ω) = 0
    · rw [h0, map_zero, zero_mul]; exact hπ
    · have hpos : 0 < w ((P.coeff i : R) : Ω) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0)
      exact (mul_lt_mul_of_pos_left hrκ hpos).trans_le (hG i)
  have hn : ∀ i n, w (PowerSeries.coeff n (Θ (P.coeff i))) ≤ w ((P.coeff i : R) : Ω) := by
    intro i n
    by_cases h0 : P.coeff i = 0
    · rw [h0, map_zero]; simp
    · exact (hΘ i h0).2 n
  have h0c : ∀ i, w (PowerSeries.coeff 0 (Θ (P.coeff i)) - ((P.coeff i : R) : Ω)) ≤ r * w ((P.coeff i : R) : Ω) := by
    intro i
    by_cases h0 : P.coeff i = 0
    · rw [h0, map_zero]; simp
    · exact (hΘ i h0).1
  have hpos : ∀ n, 0 < n → w (PowerSeries.coeff n (P.eval₂ Θ.toRingHom (PowerSeries.C T))) * r ^ n < π := by
    intro n hn0
    rw [hco]
    refine sum_lt _ _ _ _ hπ fun i _ => ?_
    rw [map_mul, map_pow]
    calc w (PowerSeries.coeff n (Θ (P.coeff i))) * w T ^ i * r ^ n ≤ w ((P.coeff i : R) : Ω) * 1 * r := by
          gcongr
          · exact hn i n
          · exact hTi i
          · calc r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one zero_le hr1 hn0
              _ = r := pow_one r
      _ = w ((P.coeff i : R) : Ω) * r := by rw [mul_one]
      _ < π := key i
  have hzero : w (PowerSeries.coeff 0 (P.eval₂ Θ.toRingHom (PowerSeries.C T))) = π := by
    have e : PowerSeries.coeff 0 (P.eval₂ Θ.toRingHom (PowerSeries.C T)) = (P.map R.val.toRingHom).eval T +
        ∑ i ∈ Finset.range (P.natDegree + 1), (PowerSeries.coeff 0 (Θ (P.coeff i)) - ((P.coeff i : R) : Ω)) * T ^ i := by
      rw [hco, hev, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsm : w (∑ i ∈ Finset.range (P.natDegree + 1),
        (PowerSeries.coeff 0 (Θ (P.coeff i)) - ((P.coeff i : R) : Ω)) * T ^ i) * 1 < π := by
      refine sum_lt _ _ _ _ hπ fun i _ => ?_
      rw [map_mul, map_pow, mul_one]
      calc w (PowerSeries.coeff 0 (Θ (P.coeff i)) - ((P.coeff i : R) : Ω)) * w T ^ i
          ≤ r * w ((P.coeff i : R) : Ω) * 1 := by
            gcongr
            · exact h0c i
            · exact hTi i
        _ = w ((P.coeff i : R) : Ω) * r := by ring
        _ < π := key i
    rw [mul_one] at hsm
    rw [e, Valuation.map_add_eq_of_lt_left _ hsm]
  refine ⟨by rw [pow_zero, mul_one]; exact hzero, fun i => ?_, fun i hi => hpos i hi⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, mul_one]; exact hzero.le
  · exact (hpos i hi).le

end

theorem existsSmoothModelOfCountable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [IsAlgClosed Ω]
    (hT : HighestTermValue Ω w) : ExistsSmoothModelOfCountable k Ω w p := by
  classical
  intro l A T a ψ j κ hAl hT1 ha hψ0 hψA hTa hj hκ1 hpσ hσκ hroot
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hσ : 0 < w (T ^ p ^ j - a) := valuation_pos (sub_ne_zero.2 hTa)
  set σ := w (T ^ p ^ j - a) with hσdef
  have hκ0 : 0 < κ := by
    rcases eq_or_ne κ 0 with rfl | h
    · simp at hσκ
    · exact pos_iff_ne_zero.2 h
  have hκ2 : κ ^ 2 ≤ κ := by rw [pow_two]; exact mul_le_of_le_one_left zero_le hκ1
  have hσκ' : σ < κ := hσκ.trans_le hκ2
  have hσ1 : σ < 1 := hσκ'.trans_le hκ1
  let ι : A →+* Ω := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨ψA, hψA'⟩ : ∃ ψA : Polynomial A, ψA.map ι = ψ := by
    have h : ψ ∈ Polynomial.lifts ι := (lifts_iff_coeff_lifts ψ).2 fun n => ⟨⟨_, hψA n⟩, rfl⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx⟩
  let a' : A := ⟨a, ha⟩
  let G : Polynomial A := X ^ p ^ j - C a'
  have hGm : G.Monic := monic_X_pow_sub_C a' hq.ne'
  have hGd : G.natDegree = p ^ j := natDegree_X_pow_sub_C _
  obtain ⟨Pi, hPideg, hexp⟩ := exists_expansion G hGm (ψA.natDegree + 1) ψA
    (Or.inr (by rw [hGd]; nlinarith))
  let Z := (Finset.range (ψA.natDegree + 1)).filter (fun k => Pi k ≠ 0)
  have hZ : ∀ k, k ∈ Z ↔ k ∈ Finset.range (ψA.natDegree + 1) ∧ Pi k ≠ 0 :=
    fun k => Finset.mem_filter
  have hZD : Z ⊆ Finset.range (ψA.natDegree + 1) := Finset.filter_subset _ _
  have hZ0 : ∀ k ∈ Finset.range (ψA.natDegree + 1), k ∉ Z → Pi k = 0 := by
    intro k hk hkZ; by_contra h; exact hkZ ((hZ k).2 ⟨hk, h⟩)
  have hPdeg : ∀ k, Pi k ≠ 0 → ((Pi k).map ι).natDegree < p ^ j := by
    intro k hk
    rw [natDegree_map_eq_of_injective hι, natDegree_lt_iff_degree_lt hk]
    have h1 := hPideg k
    rwa [show G.degree = ((p ^ j : ℕ) : WithBot ℕ) from degree_X_pow_sub_C hq a'] at h1
  have hne : ∀ k ∈ Z, (Pi k).map ι ≠ 0 := fun k hk => (Polynomial.map_ne_zero_iff hι).2 ((hZ k).1 hk).2
  have hrk : ∀ k ∈ Z, ∀ τ, ((Pi k).map ι).eval τ = 0 → κ ≤ w (T - τ) ^ p ^ j := by
    intro k hk
    have hcf : Coefficients l ((Pi k).map ι) := by
      intro i; rw [coeff_map]; exact (hAl _ ((Pi k).coeff i).2).1
    exact hroot _ (hne k hk) hcf (hPdeg k ((hZ k).1 hk).2)
  let π : ℕ → ℝ≥0 := fun k => w (((Pi k).map ι).eval T)
  have hπ : ∀ k ∈ Z, 0 < π k := by
    intro k hk
    refine valuation_pos fun h0 => ?_
    have := hrk k hk T h0
    rw [sub_self, map_zero, zero_pow hq.ne'] at this
    exact absurd this (not_le.2 hκ0)
  have hZne : Z.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply hψ0
    rw [← hψA', hexp]
    have h0 : ∀ k ∈ Finset.range (ψA.natDegree + 1), Pi k = 0 := by
      intro k hk; exact hZ0 k hk (by rw [hc]; simp)
    rw [Finset.sum_eq_zero (fun k hk => by rw [h0 k hk, zero_mul]), Polynomial.map_zero]
  let V : ℕ → ℝ≥0 := fun k => π k * σ ^ k
  let M := Z.sup' hZne V
  have hZ2 : (Z.filter (fun k => V k = M)).Nonempty := by
    obtain ⟨i, hi, hM⟩ := Finset.exists_mem_eq_sup' hZne V
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hM.symm⟩⟩
  let m := (Z.filter (fun k => V k = M)).max' hZ2
  have hm' := Finset.mem_filter.1 (Finset.max'_mem _ hZ2)
  have hm : m ∈ Z := hm'.1
  have hVm : V m = M := hm'.2
  have hV : ∀ k ∈ Z, V k ≤ V m := fun k hk => hVm ▸ Finset.le_sup' V hk
  have hV' : ∀ k ∈ Z, m < k → V k < V m := by
    intro k hk hmk
    refine lt_of_le_of_ne (hV k hk) fun h => ?_
    have h3 : k ≤ m := Finset.le_max' _ k (Finset.mem_filter.2 ⟨hk, h.trans hVm⟩)
    omega
  have hγ : 0 < π m * σ ^ m := mul_pos (hπ m hm) (pow_pos hσ m)
  let N : Finset Ω := Z.biUnion fun k => (Pi k).support.image fun i => ι ((Pi k).coeff i)
  have hNmem : ∀ k ∈ Z, ∀ i, (Pi k).coeff i ≠ 0 → ι ((Pi k).coeff i) ∈ N := by
    intro k hk i h0
    exact Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨i, Polynomial.mem_support_iff.2 h0, rfl⟩⟩
  refine ⟨N, m, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨((Pi k).coeff i).2, fun h0 => Polynomial.mem_support_iff.1 hi (hι (by rw [h0, map_zero]))⟩
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hq
    have hb1 : w b ≤ 1 := by
      have h1 : w b ^ p ^ j ≤ 1 := by rw [← map_pow, hb]; exact (hAl a ha).2
      exact (pow_le_one_iff_of_nonneg zero_le hq.ne').1 h1
    obtain ⟨s, hsdef⟩ : ∃ s, s = w (T - b) := ⟨_, rfl⟩
    have hsq : s ^ p ^ j = σ := by
      have h1 := valuation_sub_pow_sub_le w hp T b hj hT1 hb1
      rw [one_pow, mul_one, hb] at h1
      have h2 : w ((T - b) ^ p ^ j - (T ^ p ^ j - a)) < σ := by
        refine h1.trans_lt (hpσ.trans_lt ?_)
        rw [pow_two]; exact mul_lt_of_lt_one_left hσ hσ1
      have e : (T - b) ^ p ^ j = (T ^ p ^ j - a) + ((T - b) ^ p ^ j - (T ^ p ^ j - a)) := by ring
      rw [hsdef, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ h2]
    have hs : 0 < s := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with h | h
      · rw [← h, zero_pow hq.ne'] at hsq; exact absurd hsq hσ.ne
      · exact h
    let HT : Polynomial A →+* PowerSeries Ω :=
      coeToPowerSeries.ringHom.comp ((compRingHom (X + C T)).comp (mapRingHom ι))
    have hTaylorSeriesEq : ∀ P, HT P = ((taylor T (P.map ι) : Polynomial Ω) : PowerSeries Ω) := by
      intro P
      simp only [HT, RingHom.comp_apply, coe_mapRingHom, coe_compRingHom_apply,
        coeToPowerSeries.ringHom_apply, taylor_apply]
    have hHG : HighestTerm w s (HT G) (p ^ j) σ := by
      rw [hTaylorSeriesEq]
      have h1 : G.map ι = X ^ p ^ j - C a := by
        simp [G, a', ι]
      rw [h1]
      exact factor_product_bound w hp hj hT1 hσdef hsq hσ hσ1.le hpσ
    have htop := leadingTerm_expand hT hs hσ hq (fun k => HT (Pi k)) (HT G) π Z hHG hZD
      (fun k hk hkZ => by simp only [hZ0 k hk hkZ, map_zero])
      (fun k hk => ⟨hπ k hk, by
        simp only [hTaylorSeriesEq]
        refine pi_bound_on_line hT hs _ (hne k hk) fun τ hτ hle => ?_
        have h1 := hrk k hk τ hτ
        have h2 : w (T - τ) ^ p ^ j ≤ σ := hsq ▸ pow_le_pow_left₀ zero_le hle _
        exact absurd (h1.trans h2) (not_le.2 hσκ')⟩) hm hV hV'
    have hsum : HT ψA = ∑ k ∈ Finset.range (ψA.natDegree + 1), HT (Pi k) * HT G ^ k := by
      conv_lhs => rw [hexp]
      rw [RingHom.map_finsetSum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow]
    rw [← hsum, hTaylorSeriesEq, hψA'] at htop
    have hc := ((hT s hs).2.2.2.2.2.1 _ _ _ htop).2
    rw [← hc]
    exact count_taylor_coeff_le w ψ (by rw [sub_self, map_zero]; exact zero_le) hsq
  · intro R hR Θ r hr0 hrκ hΘ1 hga hNΘ φ hφ
    let ιR : A →+* R := (Subalgebra.inclusion hR).toRingHom
    let H : Polynomial A →+* PowerSeries Ω :=
      (eval₂RingHom Θ.toRingHom (PowerSeries.C T)).comp (mapRingHom ιR)
    have hHdef : ∀ P, H P = (P.map ιR).eval₂ Θ.toRingHom (PowerSeries.C T) := fun P => rfl
    have hφ' : φ = ψA.map ιR := by
      apply Polynomial.map_injective R.val.toRingHom Subtype.val_injective
      rw [hφ, Polynomial.map_map, ← hψA']
      rfl
    have hHG : H G = PowerSeries.C (T ^ p ^ j) - Θ (ιR a') := by
      rw [hHdef]
      simp [G, map_pow]
    have hmm : ∀ P : Polynomial A, (P.map ιR).map R.val.toRingHom = P.map ι := by
      intro P; rw [Polynomial.map_map]; rfl
    have htop := leadingTerm_expand hT hr0 hσ Nat.one_pos (fun k => H (Pi k)) (H G) π Z
      (by rw [hHG]; exact hga _ rfl) hZD
      (fun k hk hkZ => by simp only [hZ0 k hk hkZ, map_zero])
      (fun k hk => ⟨hπ k hk, by
        have hG' := gaussNorm_le w hT1 hκ1 ((Pi k).map ι) (hPdeg k ((hZ k).1 hk).2) (hrk k hk) (hne k hk)
        have h := pi_bound_at_theta Θ hT1 hr0 hrκ hκ1 ((Pi k).map ιR) (by rw [hmm]; exact hπ k hk)
          (fun i => by
            rw [hmm, coeff_map]
            have := hG' i
            rw [coeff_map] at this
            exact this)
          (fun i h0 => by
            rw [coeff_map] at h0 ⊢
            have h1 : (Pi k).coeff i ≠ 0 := fun h => h0 (by rw [h, map_zero])
            exact hNΘ _ (hNmem k hk i h1))
        rw [hmm] at h
        exact h⟩) hm hV hV'
    have hsum : H ψA = ∑ k ∈ Finset.range (ψA.natDegree + 1), H (Pi k) * H G ^ k := by
      conv_lhs => rw [hexp]
      rw [RingHom.map_finsetSum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow]
    refine ⟨π m * σ ^ m, hγ, ?_⟩
    rw [hφ', ← hHdef, hsum]
    simpa using htop

theorem existsSmoothModelOfCountableForAll : ExistsSmoothModelOfCountableForAll.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hg _
  have : IsAlgClosed k := hg.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
  exact existsSmoothModelOfCountable (Desingularization.SemistableReduction.RegularModels.ChartExpansion.SemistableModelExistence.leadingCoeff_valuation hg)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
