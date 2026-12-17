import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueMonomialQuotient
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

lemma totalDegree_monomial_exponentVector {B : ℕ} (J : Fin e → Fin B) :
    (monomial (exponentVector J) (1 : K')).totalDegree = ∑ a, (J a : ℕ) := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
  simp [exponentVector]

variable (s) in
noncomputable def monomialQuotientCoord {N r t m' : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (Δt h : MvPolynomial (Fin e) K') (m : ℕ) (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N)
    (i' : Fin r) : M :=
  if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m' then
    aeval s (monomial (exponentVector k.2) 1 * lt k.1 (finProdFinEquiv (l, i'))) / aeval s (Δt * h ^ m)
  else 0

lemma isBoundedDegreeQuotient_monomialQuotientCoord {N r t m₀ C m' δ : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K')
    (lev : Fin t → ℕ) (hdeg : ∀ i a, (lt i a).totalDegree ≤ lev i + C)
    (hn h0 Δt : MvPolynomial (Fin e) K') (hδ : hn.totalDegree + h0.totalDegree ≤ δ)
    (hhn : aeval s hn ≠ 0) (hh0 : aeval s h0 ≠ 0) (hΔ : aeval s Δt ≠ 0) (m : ℕ)
    (hm' : m' = m * δ + m₀) (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N) (i' : Fin r) :
    IsBoundedDegreeQuotient K' s (hn * h0 * Δt) δ (m + 1) (m₀ + C) (monomialQuotientCoord s lt lev Δt (hn * h0 * Δt) m k l i') := by
  unfold monomialQuotientCoord
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · rw [if_pos hok]
    refine ⟨monomial (exponentVector k.2) 1 * lt k.1 (finProdFinEquiv (l, i')) * (hn * h0), ?_, ?_⟩
    · have h1 := totalDegree_mul (monomial (exponentVector k.2) (1 : K') * lt k.1 (finProdFinEquiv (l, i')))
        (hn * h0)
      have h2 := totalDegree_mul (monomial (exponentVector k.2) (1 : K')) (lt k.1 (finProdFinEquiv (l, i')))
      have h3 := totalDegree_mul hn h0
      have h4 := hdeg k.1 (finProdFinEquiv (l, i'))
      rw [totalDegree_monomial_exponentVector] at h2
      have h5 : (m + 1) * δ = m * δ + δ := by ring
      rw [h5]
      generalize m * δ = P at hm' ⊢
      omega
    · rw [div_eq_div_iff (by simp [map_mul, hΔ, hhn, hh0]) (by simp [map_mul, hΔ, hhn, hh0])]
      simp only [map_mul, map_pow]; ring
  · rw [if_neg hok]; exact isBoundedDegreeQuotient_zero _ _

lemma hasIntegralCoeffs_monomial_exponentVector {B : ℕ} (J : Fin e → Fin B) : HasIntegralCoeffs K' (monomial (exponentVector J) (1 : K')) := by
  intro I; rw [coeff_monomial]; split_ifs <;> simp

lemma residueOrZero_one : residueOrZero K' 1 = 1 := by
  have := residueOrZero_coe K' 1; rw [map_one] at this; exact this

lemma reduceCoeffs_monomial_exponentVector {B : ℕ} (J : Fin e → Fin B) :
    reduceCoeffs K' (monomial (exponentVector J) (1 : K')) = monomial (exponentVector J) 1 := by
  ext I; rw [coeff_reduceCoeffs, coeff_monomial, coeff_monomial]; split_ifs
  · exact residueOrZero_one
  · exact residueOrZero_zero K'

lemma IsGaussNormPoint.isIntegralUnitDenominatorFraction_monomialQuotientCoord (H : IsGaussNormPoint K' s) {N r t m' : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K')
    (lev : Fin t → ℕ) (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (residueField K'))
    (hlt : ∀ i a, HasIntegralCoeffs K' (lt i a) ∧ reduceCoeffs K' (lt i a) = lam i a)
    (Δt h : MvPolynomial (Fin e) K') (Δ : MvPolynomial (Fin e) (residueField K'))
    (hΔt : ‖aeval s Δt‖ = 1) (hΔr : reduceCoeffs K' Δt = Δ) (hh : ‖aeval s h‖ = 1) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N) (i' : Fin r) :
    IsIntegralUnitDenominatorFraction K' s (monomialQuotientCoord s lt lev Δt h m k l i') ∧
      reduceFraction K' s (monomialQuotientCoord s lt lev Δt h m k l i') = residueMonomialQuotient K' e lam lev Δ (reduceCoeffs K' h) m k l i' := by
  unfold monomialQuotientCoord residueMonomialQuotient
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · rw [if_pos hok, if_pos hok]
    have hI := hasIntegralCoeffs_mul K' (hasIntegralCoeffs_monomial_exponentVector (K' := K') k.2) (hlt k.1 (finProdFinEquiv (l, i'))).1
    have hd : ‖aeval s (Δt * h ^ m)‖ = 1 := by
      rw [map_mul, map_pow, norm_mul, norm_pow, hΔt, hh, one_pow, one_mul]
    refine ⟨⟨_, _, hI, hd, rfl⟩, ?_⟩
    have hIh := ((H.norm_aeval_eq_one_iff h).1 hh).1
    have hIΔ := ((H.norm_aeval_eq_one_iff Δt).1 hΔt).1
    rw [H.reduceFraction_eq_div hI hd rfl, reduceCoeffs_mul K' (hasIntegralCoeffs_monomial_exponentVector k.2) (hlt _ _).1, reduceCoeffs_mul K' hIΔ (hasIntegralCoeffs_pow K' hIh m),
      reduceCoeffs_pow K' hIh, reduceCoeffs_monomial_exponentVector, (hlt _ _).2, hΔr, map_mul, map_mul, map_pow]
  · rw [if_neg hok, if_neg hok]; exact H.reduceFraction_zero

lemma IsGaussNormPoint.norm_sum_mul_pow_monomialQuotientCoord_sub_le (H : IsGaussNormPoint K' s) {N r t m' : ℕ} {β : Fin r → M} {p : ℕ} [Fact p.Prime] [CharP M p] (d : ℕ)
    (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (Δt h : MvPolynomial (Fin e) K') (hh : ‖aeval s h‖ = 1) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m' + 1))) (α' : Fin N → M) (E : Fin r → M) {θ : ℝ}
    (hθ : ‖∑ l, α' l * (∑ i', β i' * (aeval s (lt k.1 (finProdFinEquiv (l, i'))) / aeval s Δt)) ^ p ^ d
      - ∑ j, β j * E j‖ ≤ θ) :
    ‖∑ l, α' l * (∑ i', β i' * monomialQuotientCoord s lt lev Δt h m k l i') ^ p ^ d -
      ∑ j, β j * (if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m' then
        (aeval s (monomial (exponentVector k.2) (1 : K')) / aeval s h ^ m) ^ p ^ d * E j else 0)‖ ≤ θ := by
  have hD : p ^ d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold monomialQuotientCoord
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · simp only [hok, ↓reduceIte]
    set μ := aeval s (monomial (exponentVector k.2) (1 : K')) / aeval s h ^ m with hμd
    have hμ : ‖μ‖ ≤ 1 := by
      rw [hμd, norm_div, norm_pow, hh, one_pow, div_one]; exact H.norm_aeval_le_one (hasIntegralCoeffs_monomial_exponentVector k.2)
    set S : Fin N → M := fun l => ∑ i', β i' * (aeval s (lt k.1 (finProdFinEquiv (l, i'))) / aeval s Δt)
    have hw : ∀ l, ∑ i', β i' * (aeval s (monomial (exponentVector k.2) 1 * lt k.1 (finProdFinEquiv (l, i'))) /
        aeval s (Δt * h ^ m)) = μ * S l := by
      intro l; simp only [S, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i' _
      rw [map_mul, map_mul, map_pow, mul_comm (aeval s Δt), mul_div_mul_comm, hμd]; ring
    simp only [hw]
    have : ∑ l, α' l * (μ * S l) ^ p ^ d - ∑ j, β j * (μ ^ p ^ d * E j) =
        μ ^ p ^ d * (∑ l, α' l * S l ^ p ^ d - ∑ j, β j * E j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1
      · apply Finset.sum_congr rfl; intro l _; rw [mul_pow]; ring
      · apply Finset.sum_congr rfl; intro j _; ring
    rw [this, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hμ)).trans hθ
  · simp only [hok, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_pow hD, sub_zero, norm_zero]
    exact le_trans (norm_nonneg _) hθ

lemma isBoundedDegreeQuotient_ite_monomial_div_pow_mul {t m' m m₀ δ : ℕ} (lev : Fin t → ℕ) (h : MvPolynomial (Fin e) K') (D : ℕ)
    (hm' : m' = m * δ + m₀) (k : Fin t × (Fin e → Fin (m' + 1))) (πt : MvPolynomial (Fin e) K')
    (hπ : πt.totalDegree ≤ D * lev k.1) :
    IsBoundedDegreeQuotient K' s h δ (D * m) (D * m₀) (if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m' then
      (aeval s (monomial (exponentVector k.2) (1 : K')) / aeval s h ^ m) ^ D * aeval s πt else 0) := by
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · rw [if_pos hok]
    refine ⟨monomial (exponentVector k.2) 1 ^ D * πt, ?_, ?_⟩
    · have h1 := totalDegree_mul (monomial (exponentVector k.2) (1 : K') ^ D) πt
      have h2 := totalDegree_pow (monomial (exponentVector k.2) (1 : K')) D
      rw [totalDegree_monomial_exponentVector] at h2
      have h3 : D * (∑ a, (k.2 a : ℕ)) + D * lev k.1 ≤ D * m' := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hok
      have h4 : D * m' = D * m * δ + D * m₀ := by rw [hm']; ring
      omega
    · rw [map_mul, map_pow, div_pow, ← pow_mul, mul_comm m D]; ring
  · rw [if_neg hok]; exact isBoundedDegreeQuotient_zero _ _

lemma exists_monomialQuotientCoord_eq_div {N r t m' : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (Δt h : MvPolynomial (Fin e) K') (m : ℕ) (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N)
    (i' : Fin r) : ∃ g : MvPolynomial (Fin e) K',
      monomialQuotientCoord s lt lev Δt h m k l i' = aeval s g / aeval s (Δt * h ^ m) := by
  unfold monomialQuotientCoord
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
