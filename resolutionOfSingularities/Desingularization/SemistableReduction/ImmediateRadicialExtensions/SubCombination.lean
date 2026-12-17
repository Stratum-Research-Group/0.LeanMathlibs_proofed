import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MonomialQuotientCoord
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

omit [CharP M p] in
lemma pow_mul_two_le_pow_of_lt {i d : ℕ} (hi : i < d) : p ^ i * 2 ≤ p ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have : p ^ d = p ^ i * p ^ (d - i) := by rw [← pow_add]; congr 1; omega
  rw [this]; apply Nat.mul_le_mul_left
  calc 2 ≤ p := hp
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (d - i) := Nat.pow_le_pow_right (by omega) (by omega)

theorem IsGaussNormPoint.isNearBoundedDegreeCombination_of_sub_combination (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {N c d t T Q C Gd m m₀ m' δ : ℕ}
    (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1)
    (hn h0 Δt : MvPolynomial (Fin e) K') (hhn : ‖aeval s hn‖ = 1) (hh0 : ‖aeval s h0‖ = 1)
    (hΔ : ‖aeval s Δt‖ = 1) (hδ : δ = hn.totalDegree + h0.totalDegree + Δt.totalDegree)
    (hm : 2 ≤ m) (hm₀ : Q + C + Gd ≤ m₀) (hm' : m' = m * δ + m₀)
    (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (hdeg : ∀ i a, (lt i a).totalDegree ≤ lev i + C)
    (πt : Fin t → Fin (c * r) → MvPolynomial (Fin e) K')
    (hπ : ∀ i b, (πt i b).totalDegree ≤ p ^ d * lev i)
    {θ R : ℝ} (hθ0 : 0 ≤ θ) (hR1 : 1 ≤ R) (hRθ : R ^ p ^ d * θ < 1) (hR2 : R ^ p ^ d * (1 / 2) < 1)
    (hθ : ∀ i b, ‖∑ l, α l d b * (∑ i', β i' * (aeval s (lt i (finProdFinEquiv (l, i'))) /
      aeval s Δt)) ^ p ^ d - ∑ j, β j * aeval s (πt i (finProdFinEquiv (b, j)))‖ ≤ θ)
    (γq : ℕ → Fin c → Fin N → Fin r → Fin r → MvPolynomial (Fin e) K')
    (hγq : ∀ i b l i' j, (γq i b l i' j).totalDegree ≤ Q)
    (hγc : ∀ i < d, ∀ b l i', ‖α l i b * β i' ^ p ^ i -
      ∑ j, β j * (aeval s (γq i b l i' j) / aeval s h0)‖ ≤ 1 / 2)
    (G : Fin c → Fin r → MvPolynomial (Fin e) K') (hG : ∀ b j, (G b j).totalDegree ≤ Gd)
    (ξ : Fin N → M) (hξG : ∀ b, ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * ξ l ^ p ^ i -
      ∑ j, β j * (aeval s (G b j) / aeval s hn)‖ < 1)
    (kk : Fin T → Fin t × (Fin e → Fin (m' + 1))) (a : Fin T → K') (ha : ∀ q, ‖(a q : M)‖ ≤ R)
    (hc : ∀ l, ‖(∑ q, (a q : M) • (fun l => ∑ i', β i' *
      monomialQuotientCoord s lt lev Δt (hn * h0 * Δt) m (kk q) l i')) l‖ ≤ R) (b : Fin c) :
    IsNearBoundedDegreeCombination K' s β (hn * h0 * Δt) δ (p ^ d * m) (p ^ d * m₀)
      (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (ξ - ∑ q, (a q : M) •
        (fun l => ∑ i', β i' * monomialQuotientCoord s lt lev Δt (hn * h0 * Δt) m (kk q) l i')) l ^ p ^ i) := by
  set h := hn * h0 * Δt with hhd
  set w : Fin T → Fin N → M := fun q l => ∑ i', β i' * monomialQuotientCoord s lt lev Δt h m (kk q) l i' with hwd
  set cc : Fin N → M := ∑ q, (a q : M) • w q with hccd
  have hne : ∀ {g : MvPolynomial (Fin e) K'}, ‖aeval s g‖ = 1 → aeval s g ≠ 0 := fun hg => aeval_ne_zero_of_norm_eq_one hg
  have hh1 : ‖aeval s h‖ = 1 := by rw [hhd, map_mul, map_mul, norm_mul, norm_mul, hhn, hh0, hΔ]; simp
  have hhe : aeval s h ≠ 0 := hne hh1
  have hδ' : h.totalDegree ≤ δ := by
    rw [hδ, hhd]
    have := totalDegree_mul hn h0; have := totalDegree_mul (hn * h0) Δt; omega
  have hD1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  simp only [Pi.sub_apply]
  rw [sum_mul_sub_pow_prime_pow α d ξ cc b]
  apply isNearBoundedDegreeCombination_sub
  · have base : IsNearBoundedDegreeCombination K' s β h δ 1 Gd (∑ j, β j * (aeval s (G b j) / aeval s hn)) := by
      refine ⟨fun j => aeval s (G b j) / aeval s hn, fun j => ⟨G b j * h0 * Δt, ?_, ?_⟩, by simp⟩
      · have h1 := totalDegree_mul (G b j * h0) Δt
        have h2 := totalDegree_mul (G b j) h0
        have := hG b j
        rw [hδ]; omega
      · rw [pow_one, div_eq_div_iff (hne hhn) hhe, hhd]; simp only [map_mul]; ring
    refine isNearBoundedDegreeCombination_mono hhe hδ' (isNearBoundedDegreeCombination_of_norm_sub_lt_one base (hξG b)) ?_ ?_
    · nlinarith
    · nlinarith
  · have hsplit : ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * cc l ^ p ^ i =
        ∑ i ∈ Finset.range d, ∑ l, α l i b * cc l ^ p ^ i + ∑ l, α l d b * cc l ^ p ^ d := by
      rw [Finset.sum_comm, Finset.sum_range_succ]
    rw [hsplit]
    apply isNearBoundedDegreeCombination_add
    · apply isNearBoundedDegreeCombination_sum; intro i hi
      rw [Finset.mem_range] at hi
      set σ : Fin N → Fin r → M := fun l i' => ∑ q, (a q : M) * monomialQuotientCoord s lt lev Δt h m (kk q) l i'
        with hσd
      have hcσ : ∀ l, cc l = ∑ i', β i' * σ l i' := by
        intro l; rw [hccd, Finset.sum_apply]
        simp only [hwd, hσd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i' _
        apply Finset.sum_congr rfl; intro q _; ring
      have hKs : ∀ l i', IsUnitDenominatorFraction K' s (σ l i') := by
        intro l i'
        choose g hg using fun q => exists_monomialQuotientCoord_eq_div (s := s) lt lev Δt h m (kk q) l i'
        refine ⟨∑ q, MvPolynomial.C (a q) * g q, Δt * h ^ m, by
          rw [map_mul, map_pow, norm_mul, norm_pow, hΔ, hh1]; simp, ?_⟩
        rw [hσd]; simp only [hg, map_sum, map_mul, aeval_C, Finset.sum_div]
        apply Finset.sum_congr rfl; intro q _; rw [mul_div_assoc]; rfl
      have hσR : ∀ l i', ‖σ l i'‖ ≤ R := fun l i' =>
        (norm_le_norm_sum_of_isUnitDenominatorFraction hβ H (σ l) (hKs l) i').trans (by rw [← hcσ]; exact hc l)
      have hσS : ∀ l i', IsBoundedDegreeQuotient K' s h δ (m + 1) (m₀ + C) (σ l i') := fun l i' =>
        isBoundedDegreeQuotient_sum _ _ (fun q _ => isBoundedDegreeQuotient_const_mul _ (isBoundedDegreeQuotient_monomialQuotientCoord lt lev hdeg hn h0 Δt (by rw [hδ]; omega)
          (hne hhn) (hne hh0) (hne hΔ) m hm' (kk q) l i'))
      have hγS : ∀ l i' j, IsBoundedDegreeQuotient K' s h δ 1 Q (aeval s (γq i b l i' j) / aeval s h0) := by
        intro l i' j
        refine ⟨γq i b l i' j * hn * Δt, ?_, ?_⟩
        · have h1 := totalDegree_mul (γq i b l i' j * hn) Δt
          have h2 := totalDegree_mul (γq i b l i' j) hn
          have := hγq i b l i' j
          rw [hδ]; omega
        · rw [pow_one, div_eq_div_iff (hne hh0) hhe, hhd]; simp only [map_mul]; ring
      have hRi : R ^ p ^ i * (1 / 2) < 1 := lt_of_le_of_lt (by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact pow_le_pow_right₀ hR1 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi.le)) hR2
      have hl := isNearBoundedDegreeCombination_sum_mul_pow_sum_mul (β := β) (h := h) (δ := δ) i (fun l => α l i b) σ
        (fun l i' j => aeval s (γq i b l i' j) / aeval s h0) (by linarith) (by norm_num) hRi hσR
        hσS hγS (fun l i' => hγc i hi b l i')
      have hsum_eq : ∑ l, α l i b * cc l ^ p ^ i =
          ∑ l, α l i b * (∑ i', β i' * σ l i') ^ p ^ i := by
        apply Finset.sum_congr rfl; intro l _; rw [hcσ]
      rw [hsum_eq]
      have h1 := pow_mul_two_le_pow_of_lt (p := p) hi
      have h2 : 1 ≤ p ^ i := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      refine isNearBoundedDegreeCombination_mono hhe hδ' hl ?_ ?_
      · have h3 : p ^ i * 2 * m ≤ p ^ d * m := Nat.mul_le_mul_right m h1
        have h4 : p ^ i * 2 ≤ p ^ i * m := Nat.mul_le_mul_left _ hm
        nlinarith
      · have h3 : p ^ i * 2 * m₀ ≤ p ^ d * m₀ := Nat.mul_le_mul_right m₀ h1
        have h4 : p ^ i * (Q + C + Gd) ≤ p ^ i * m₀ := Nat.mul_le_mul_left _ hm₀
        have h5 : Q ≤ p ^ i * Q := Nat.le_mul_of_pos_left Q h2
        nlinarith
    · exact isNearBoundedDegreeCombination_sum_mul_pow_sum_smul d (fun l => α l d b) w a (by linarith) hθ0 ha hRθ
        (fun q j => if (∑ a, ((kk q).2 a : ℕ)) + lev (kk q).1 ≤ m' then
          (aeval s (monomial (exponentVector (kk q).2) (1 : K')) / aeval s h ^ m) ^ p ^ d *
            aeval s (πt (kk q).1 (finProdFinEquiv (b, j))) else 0)
        (fun q j => isBoundedDegreeQuotient_ite_monomial_div_pow_mul lev h (p ^ d) hm' (kk q) _ (hπ _ _))
        (fun q => H.norm_sum_mul_pow_monomialQuotientCoord_sub_le d lt lev Δt h hh1 m (kk q) _ _ (hθ (kk q).1 b))

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
