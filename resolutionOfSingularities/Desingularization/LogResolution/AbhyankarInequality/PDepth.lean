import Desingularization.LogResolution.AbhyankarInequality.NearSeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem exists_near_of_simple_root_of_leading_terms [IsAlgClosed Ω] (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    {E : IntermediateField k Ω} (hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a)
    (hkE : separableClosureRestrictScalars κ₀ ≤ E) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) :
    ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1 := by
  classical
  intro G hm hG θ hθ hD
  have hch : ∀ i, ∃ c ∈ separableClosureRestrictScalars κ₀, w (G.coeff i - c) < 1 := fun i =>
    exists_valuation_sub_lt_one_of_valuation_le_one hκ₀ hx hLeadE (hG i).1 (hG i).2
  choose cf hcf hcfw using hch
  let n := G.natDegree
  let cf' : ℕ → Ω := fun i => if i = n then 1 else cf i
  let G₀ : Polynomial Ω := ∑ i ∈ Finset.range (n + 1), monomial i (cf' i)
  have hc : ∀ j, G₀.coeff j = if j ≤ n then cf' j else 0 := by
    intro j
    simp only [G₀, finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_iff]
  have hcf' : ∀ i, cf' i ∈ separableClosureRestrictScalars κ₀ := fun i => by
    simp only [cf']; split_ifs
    · exact one_mem _
    · exact hcf i
  have hcoef₀ : ∀ i, G₀.coeff i ∈ separableClosureRestrictScalars κ₀ ∧ w (G₀.coeff i) ≤ 1 := by
    intro i
    have hm' : G₀.coeff i ∈ separableClosureRestrictScalars κ₀ := by rw [hc]; split_ifs; exacts [hcf' i, zero_mem _]
    refine ⟨hm', ?_⟩
    by_cases h0 : G₀.coeff i = 0
    · rw [h0, map_zero]; exact zero_le
    · rw [valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ _ hm' h0]
  have hm₀ : G₀.Monic := (PGroupGalois.monic_and_natDegree_eq_of_coeff G₀ n (by rw [hc]; simp [cf'])
    (fun i hi => by rw [hc, if_neg (by omega)])).1
  have hdiff : ∀ i, w ((G - G₀).coeff i) < 1 := by
    intro i
    rw [coeff_sub, hc]
    split_ifs with h1
    · by_cases h2 : i = n
      · subst h2; simp only [cf', if_true]; rw [hm.coeff_natDegree, sub_self, map_zero]
        exact zero_lt_one
      · simp only [cf', if_neg h2]; exact hcfw i
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, map_zero]; exact zero_lt_one
  have hθ1 : w θ ≤ 1 := SeparableClosureField.valuation_root_le_one_of_monic hm (fun i => (hG i).2) hθ
  have hev : w (G₀.eval θ) < 1 := by
    have e : G₀.eval θ = -(G - G₀).eval θ := by rw [eval_sub, hθ]; ring
    rw [e, Valuation.map_neg]; exact PGroupGalois.valuation_eval_lt_one _ hdiff hθ1
  have hD0 : w ((derivative G₀).eval θ) = 1 := by
    rw [← hD]
    apply Valuation.map_eq_of_sub_lt
    rw [hD]
    have e : (derivative G₀).eval θ - (derivative G).eval θ = -(derivative (G - G₀)).eval θ := by
      rw [derivative_sub, eval_sub]; ring
    rw [e, Valuation.map_neg]
    refine PGroupGalois.valuation_eval_lt_one _ (fun i => ?_) hθ1
    rw [coeff_derivative, map_mul]
    have h2 : w ((i : Ω) + 1) ≤ 1 := by
      have : ((i : Ω) + 1) = ((i + 1 : ℕ) : Ω) := by push_cast; ring
      rw [this]; exact hnat _
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hdiff _) h2
  obtain ⟨c, hc', hwc⟩ := PGroupGalois.exists_mem_valuation_sub_lt_one_of_approx_root (separableClosureRestrictScalars κ₀) hnat exists_near_separableClosureRestrictScalars_of_simple_root G₀ hm₀ hcoef₀ θ hθ1 hev hD0
  exact ⟨c, hkE hc', hwc⟩

noncomputable def pDepth (w : Valuation Ω ℝ≥0) (κ₀ : IntermediateField k Ω) (p : ℕ) {r : ℕ}
    (x : Fin r → Ω) (v : ℝ≥0) : ℕ :=
  sSup {j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = v}

theorem bddAbove_exponents_of_valuation_ne_one (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (h1 : w t ≠ 1) :
    BddAbove {j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = w t} := by
  obtain ⟨N, hN, c, hc, hc0, a, h⟩ := ht
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
  have hA : w t ^ N = ∏ i, w (x i) ^ a i := by
    rw [← map_pow, h, map_mul, valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ c hc hc0, one_mul, valuation_prod_zpow]
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply h1
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one] at hA
    exact (pow_eq_one_iff_of_nonneg zero_le hN0).1 hA
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  refine ⟨(a i).natAbs, ?_⟩
  rintro j ⟨s, ⟨M, hM, d, hd, hd0, b, hs⟩, hsj⟩
  have hB : w s ^ M = ∏ i, w (x i) ^ b i := by
    rw [← map_pow, hs, map_mul, valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ d hd hd0, one_mul, valuation_prod_zpow]
  have hx0 : ∀ i, w (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hx.1 i)
  have hBne : (∏ i, w (x i) ^ b i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  have hAB : (∏ i, w (x i) ^ a i) ^ M = (∏ i, w (x i) ^ b i) ^ (p ^ j * N) := by
    rw [← hA, ← hB, ← hsj]; ring
  have hprod : ∏ i, w (x i) ^ (a i * (M : ℤ) - b i * ((p ^ j * N : ℕ) : ℤ)) = 1 := by
    have : ∏ i, w (x i) ^ (a i * (M : ℤ) - b i * ((p ^ j * N : ℕ) : ℤ)) =
        (∏ i, w (x i) ^ a i) ^ M * ((∏ i, w (x i) ^ b i) ^ (p ^ j * N))⁻¹ := by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hx0 i), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [this, hAB, mul_inv_cancel₀ (pow_ne_zero _ hBne)]
  have hz : a i * (M : ℤ) - b i * ((p ^ j * N : ℕ) : ℤ) = 0 := congr_fun (hx.2 _ hprod) i
  have heq : (a i).natAbs * M = (b i).natAbs * (p ^ j * N) := by
    have := congr_arg Int.natAbs (sub_eq_zero.1 hz)
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime (p ^ j) M :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hpf.out).2 hM)
  have hdvd : p ^ j ∣ (a i).natAbs :=
    hcop.dvd_of_dvd_mul_right ⟨(b i).natAbs * N, by rw [heq]; ring⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hi) hdvd
  exact (Nat.lt_pow_self hpf.out.one_lt).le.trans hle

theorem pDepth_lt_pDepth_pow (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (h1 : w t ≠ 1) :
    pDepth w κ₀ p x (w t) < pDepth w κ₀ p x (w t ^ p) := by
  have hb1 := bddAbove_exponents_of_valuation_ne_one hκ₀ hx ht h1
  have htp : t ^ p ∈ primeToPRootsOfTerms κ₀ p x := pow_mem_primeToPRootsOfTerms hx ht p
  have h1p : w (t ^ p) ≠ 1 := by
    rw [map_pow]; exact fun h => h1 ((pow_eq_one_iff_of_nonneg zero_le hpf.out.ne_zero).1 h)
  have hb2 := bddAbove_exponents_of_valuation_ne_one hκ₀ hx htp h1p
  rw [map_pow] at hb2
  have hne : ({j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = w t} : Set ℕ).Nonempty := ⟨0, t, ht, by simp⟩
  obtain ⟨s, hs, hsj⟩ := Nat.sSup_mem hne hb1
  have hmem : pDepth w κ₀ p x (w t) + 1 ∈ {j | ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w s ^ p ^ j = w t ^ p} :=
    ⟨s, hs, by rw [pow_succ, pow_mul]; exact congrArg (· ^ p) hsj⟩
  exact Nat.lt_of_succ_le (le_csSup hb2 hmem)

end Desingularization.LogResolution.Henselization.PrimeToPRoots
