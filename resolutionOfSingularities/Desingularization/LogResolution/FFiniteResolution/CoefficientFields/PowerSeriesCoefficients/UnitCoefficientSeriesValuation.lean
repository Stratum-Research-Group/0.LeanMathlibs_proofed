import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueSubfield
open scoped NNReal
open Polynomial Finset
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSums

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_eval_le_of_coeff_le (P : Polynomial Ω) {θ : ℝ≥0} (h : ∀ i, w (P.coeff i) ≤ θ) {z : Ω} (hz : w z ≤ 1) : w (P.eval z) ≤ θ := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans (h i)

theorem valuation_eq_one_of_hasSum_of_unit_coeffs {uu : ℕ → Ω} (h0 : w (uu 0) = 1) (h1 : ∀ i, 1 ≤ i → w (uu i) < 1) {z s : Ω} (hz : w z ≤ 1)
    (hs : ValuationHasSum w (fun i => uu i * z ^ i) s) : w s = 1 := by
  obtain ⟨N, hN⟩ := hs 1 one_pos
  have h2 := hN (N + 1) (by omega)
  rw [Finset.sum_range_succ', pow_zero, mul_one] at h2
  have h3 : w (∑ i ∈ range N, uu (i + 1) * z ^ (i + 1)) < 1 := w.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans_lt (h1 _ (by omega))
  rw [← h0]
  refine w.map_eq_of_sub_lt ?_
  rw [h0, show s - uu 0 = (s - (∑ i ∈ range N, uu (i + 1) * z ^ (i + 1) + uu 0)) +
    ∑ i ∈ range N, uu (i + 1) * z ^ (i + 1) by ring]
  exact w.map_add_lt h2 h3

theorem valuation_lt_of_hasSum_choose_mul_of_factorization (p : ℕ) [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (Ψ uu : ℕ → Ω) (ψ0 : Ω)
    (hψ0 : ψ0 ≠ 0) (K q : ℕ) (hq : 0 < q) (Pk : ℕ → Polynomial Ω) {ζ a : Ω} (hζ : w ζ = 1) (hs : w (ζ ^ q - a) < 1)
    (hu0 : w (uu 0) = 1) (hu1 : ∀ i, 1 ≤ i → w (uu i) < 1) (hP1 : ∀ k i, w ((Pk k).coeff i) ≤ 1)
    (hd : ∀ k, (Pk k).natDegree < q) (hm : (Pk K).Monic) (k0 : ℕ) (hsm : ∀ k < k0, ∀ i, w ((Pk k).coeff i) < 1)
    (hid : ∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun i => Ψ i * z ^ i) (ψ0 * sU * ∑ k ∈ range (K + 1), (Pk k).eval z * (z ^ q - a) ^ k))
    {M : ℝ≥0} (hM : ∀ t, w (Ψ t) ≤ M) (hx : ∃ x : Ω, 0 < w x ∧ w x < 1) :
    ∀ i < k0, ∀ b : Ω, ValuationHasSum w (fun t => ((t.choose i : ℕ) : Ω) * (Ψ t * ζ ^ t)) b → w b < M := by
  classical
  intro i hi b hb
  have hψM : w ψ0 ≤ M := by
    set W := ∑ k ∈ range (K + 1), Pk k * (X ^ q - C a) ^ k with hW
    have hWm : W.Monic := RootOfUnityAverage.monic_sum_mul_X_pow_sub_C_pow q K Pk a hq hd hm
    obtain ⟨ω, hω, hWω⟩ : ∃ ω : Ω, w ω = 1 ∧ 1 ≤ w (W.eval ω) := by
      by_contra h
      push Not at h
      have := valuation_coeff_lt_of_forall_valuation_eq_one w p W.coeff one_pos (W.natDegree + 1)
        (fun n hn => by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact one_pos)
        (fun ω hω => ⟨W.eval ω, fun ε hε => ⟨W.natDegree + 1, fun N hN => by
          rw [← eval_eq_sum_range' (by omega), sub_self, map_zero]; exact hε⟩, h ω hω⟩) W.natDegree
      rw [hWm.coeff_natDegree, map_one] at this
      exact lt_irrefl _ this
    obtain ⟨sU, h1, h2⟩ := hid ω hω.le
    have h3 := valuation_le_of_valuationHasSum w h2 (c := M) fun t => by rw [map_mul, map_pow, hω, one_pow, mul_one]; exact hM t
    have e : ∑ k ∈ range (K + 1), (Pk k).eval ω * (ω ^ q - a) ^ k = W.eval ω := by
      simp [hW, eval_finsetSum]
    rw [e, map_mul, map_mul, valuation_eq_one_of_hasSum_of_unit_coeffs w hu0 hu1 hω.le h1, mul_one] at h3
    exact (le_mul_of_one_le_right zero_le hWω).trans h3
  have hM0 : 0 < M := lt_of_lt_of_le (by simpa [zero_lt_iff] using hψ0) hψM
  have ht0 : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ t, N ≤ t → w (Ψ t) < ε := fun ε hε => by
    obtain ⟨sU, -, h2⟩ := hid 1 (by simp)
    obtain ⟨N, hN⟩ := eventually_valuation_lt_of_valuationHasSum w h2 ε hε
    exact ⟨N, fun t ht => by simpa using hN t ht⟩
  let A : ℕ → ℕ → Ω := fun n t => ((t.choose n : ℕ) : Ω) * (Ψ t * ζ ^ t)
  have hA : ∀ n t, w (A n t) ≤ w (Ψ t) := fun n t => by
    simp only [A]
    rw [map_mul, map_mul, map_pow, hζ, one_pow, mul_one]
    exact mul_le_of_le_one_left zero_le (valuation_natCast_le_one w _)
  have hex : ∀ n, ∃ s, ValuationHasSum w (A n) s := fun n => exists_valuationHasSum_of_tendsto_zero w hc fun ε hε => by
    obtain ⟨N, hN⟩ := ht0 ε hε
    exact ⟨N, fun t ht => (hA n t).trans_lt (hN t ht)⟩
  choose bb hbb using hex
  have hbM : ∀ n, w (bb n) ≤ M := fun n => valuation_le_of_valuationHasSum w (hbb n) fun t => (hA n t).trans (hM t)
  rw [valuationHasSum_unique w hb (hbb i)]
  let θ : ℝ≥0 := max (((range k0) ×ˢ (range q)).sup fun x => w ((Pk x.1).coeff x.2)) (w (ζ ^ q - a))
  have hθ1 : θ < 1 := max_lt ((Finset.sup_lt_iff one_pos).2 fun x hx =>
    hsm _ (Finset.mem_range.1 (Finset.mem_product.1 hx).1) _) hs
  have hθ : ∀ k < k0, ∀ n, w ((Pk k).coeff n) ≤ θ := fun k hk n => by
    by_cases hn : n < q
    · exact le_max_of_le_left (Finset.le_sup (f := fun x : ℕ × ℕ => w ((Pk x.1).coeff x.2))
        (b := (k, n)) (Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_range.2 hn⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hd k; omega), map_zero]; exact zero_le
  obtain ⟨x, hx0, hx1⟩ := hx
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pow_pos hx0 (i + 1)) hθ1
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq x (n := n + 1) (by omega)
  set ρ := w η with hρ
  have hρn : ρ ^ (n + 1) = w x := by rw [hρ, ← map_pow, hη]
  have hρ0 : 0 < ρ := by
    rw [pos_iff_ne_zero]; intro h; rw [h, zero_pow (by omega)] at hρn; exact hx0.ne hρn
  have hρ1 : ρ < 1 := by
    by_contra h
    exact absurd (hρn ▸ hx1) (not_lt.2 (one_le_pow₀ (not_lt.1 h)))
  have hθρ : θ < ρ ^ (i + 1) := by
    refine lt_of_pow_lt_pow_left₀ (n + 1) zero_le ?_
    rw [← pow_mul, mul_comm, pow_mul, hρn]
    exact (pow_le_pow_of_le_one zero_le hθ1.le (by omega)).trans_lt hn
  have hlt : ∀ m, i < m → ρ ^ m < ρ ^ i := fun m h => pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 h
  have key := valuation_coeff_lt_of_forall_valuation_eq_one w p (fun m => bb m * η ^ m) (B := M * ρ ^ i) (mul_pos hM0 (pow_pos hρ0 i)) (i + 1)
    (fun m hm => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' (hbM m) le_rfl).trans_lt (mul_lt_mul_of_pos_left (hlt m hm) hM0)) (fun ω hω => ?_) i
  · rw [map_mul, map_pow] at key
    exact lt_of_mul_lt_mul_right key zero_le
  set y := η * ω with hy
  have hwy : w y = ρ := by rw [hy, map_mul, hω, mul_one]
  have hyi : ∀ m, w (y ^ m) ≤ 1 := fun m => by rw [map_pow, hwy]; exact pow_le_one₀ zero_le hρ1.le
  have hz1 : w (ζ * (y + 1)) ≤ 1 := by
    rw [map_mul, hζ, one_mul]; exact (w.map_add _ _).trans (max_le (hwy ▸ hρ1.le) (by simp))
  obtain ⟨sU, h1, h2⟩ := hid _ hz1
  refine ⟨ψ0 * sU * ∑ k ∈ range (K + 1), (Pk k).eval (ζ * (y + 1)) * ((ζ * (y + 1)) ^ q - a) ^ k, ?_, ?_⟩
  · have h3 := CoeffBoundedSeries.valuationHasSum_rowSums_of_columnSums w (fun m t => A m t * y ^ m) (fun ε hε => ?_) _ (fun m => valuationHasSum_mul_const w (hbb m) (hyi m)) _
      (fun t => ?_) h2
    · simpa only [hy, mul_pow, mul_assoc] using h3
    · obtain ⟨N1, g1⟩ := ht0 ε hε
      obtain ⟨N2, g2⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε hM0) hρ1
      refine ⟨max N1 N2, fun m t h => ?_⟩
      rw [map_mul]
      rcases h with h | h
      · rw [map_pow, hwy]
        rw [lt_div_iff₀ hM0, mul_comm] at g2
        exact (mul_le_mul' ((hA m t).trans (hM t))
          (pow_le_pow_of_le_one zero_le hρ1.le (le_of_max_le_right h))).trans_lt g2
      · exact ((mul_le_of_le_one_right zero_le (hyi m)).trans (hA m t)).trans_lt (g1 t (le_of_max_le_left h))
    · intro ε hε
      refine ⟨t + 1, fun N hN => ?_⟩
      have e : ∑ m ∈ range N, A m t * y ^ m = Ψ t * (ζ * (y + 1)) ^ t := by
        rw [← Finset.sum_subset (Finset.range_subset_range.2 hN) (fun m _ hm => by
          simp only [A]; rw [Nat.choose_eq_zero_of_lt (by simp at hm; omega)]; simp)]
        rw [mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp only [A]; ring
      rw [e, sub_self, map_zero]; exact hε
  · have hG : w ((ζ * (y + 1)) ^ q - a) ≤ ρ := by
      rw [show (ζ * (y + 1)) ^ q - a = ((ζ * (y + 1)) ^ q - ζ ^ q) + (ζ ^ q - a) by ring]
      refine (w.map_add _ _).trans (max_le ((valuation_pow_sub_pow_le w hz1 hζ.le q).trans_eq ?_) ?_)
      · rw [show ζ * (y + 1) - ζ = ζ * y by ring, map_mul, hζ, one_mul, hwy]
      · exact ((le_max_right _ _).trans hθρ.le).trans (pow_le_of_le_one zero_le hρ1.le (by omega))
    rw [map_mul, map_mul, valuation_eq_one_of_hasSum_of_unit_coeffs w hu0 hu1 hz1 h1, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' hψM le_rfl) (mul_lt_mul_of_pos_left ?_ hM0)
    refine w.map_sum_lt (pow_pos hρ0 i).ne' fun k _ => ?_
    rw [map_mul, map_pow]
    by_cases hk : k < k0
    · refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (hG.trans hρ1.le))).trans_lt ?_
      exact (valuation_eval_le_of_coeff_le w _ (hθ k hk) hz1).trans_lt (hθρ.trans (hlt _ (by omega)))
    · refine (mul_le_of_le_one_left zero_le (valuation_eval_le_of_coeff_le w _ (hP1 k) hz1)).trans_lt ?_
      exact (pow_le_pow_left₀ zero_le hG k).trans_lt (hlt k (by omega))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
