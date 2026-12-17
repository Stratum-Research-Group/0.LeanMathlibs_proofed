import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.SeriesFamilies.WeightedGaussNorm
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension

section
variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] {a : S → ℝ} {r : ι → ℝ}

theorem mul_monomialWeight_add_eq_weightedCoeff_mul (h : IsUltrametricMulSeminorm a) (p q : MvPolynomial ι S) (x y : ι →₀ ℕ) :
    a (MvPolynomial.coeff x p * MvPolynomial.coeff y q) * monomialWeight r (x + y) = weightedCoeff a r p x * weightedCoeff a r q y := by
  unfold weightedCoeff
  rw [h.mul, monomialWeight_add]
  ring

theorem weightedGaussNorm_mul_le (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p * q) ≤ weightedGaussNorm a r p * weightedGaussNorm a r q := by
  classical
  apply weightedGaussNorm_le
  intro d
  have hw := monomialWeight_pos r hr d
  unfold weightedCoeff
  rw [MvPolynomial.coeff_mul]
  have ht : 0 ≤ weightedGaussNorm a r p * weightedGaussNorm a r q / monomialWeight r d :=
    div_nonneg (mul_nonneg (weightedGaussNorm_nonneg h hr p) (weightedGaussNorm_nonneg h hr q)) hw.le
  have hs := h.map_sum_le (Finset.HasAntidiagonal.antidiagonal d)
    (fun x => MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) ht
    (fun x hx => by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [le_div_iff₀ hw, ← hx, mul_monomialWeight_add_eq_weightedCoeff_mul h]
      exact mul_le_mul (weightedCoeff_le_weightedGaussNorm h hr p _) (weightedCoeff_le_weightedGaussNorm h hr q _) (weightedCoeff_nonneg h hr q _) (weightedGaussNorm_nonneg h hr p))
  calc _ ≤ weightedGaussNorm a r p * weightedGaussNorm a r q / monomialWeight r d * monomialWeight r d := mul_le_mul_of_nonneg_right hs hw.le
    _ = _ := div_mul_cancel₀ _ hw.ne'

theorem le_weightedGaussNorm_mul_of_pos (m : MonomialOrder ι) (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S)
    (hp : 0 < weightedGaussNorm a r p) (hq : 0 < weightedGaussNorm a r q) : weightedGaussNorm a r p * weightedGaussNorm a r q ≤ weightedGaussNorm a r (p * q) := by
  classical
  have hmax : ∀ f : MvPolynomial ι S, 0 < weightedGaussNorm a r f → ∃ d₀, weightedCoeff a r f d₀ = weightedGaussNorm a r f ∧
      ∀ d, weightedCoeff a r f d = weightedGaussNorm a r f → m.toSyn d ≤ m.toSyn d₀ := by
    intro f hf
    obtain ⟨d, hd⟩ := exists_weightedGaussNorm_eq_weightedCoeff h hr f
    have hdM : d ∈ f.support.filter (fun d => weightedCoeff a r f d = weightedGaussNorm a r f) := by
      refine Finset.mem_filter.2 ⟨?_, hd.symm⟩
      by_contra hn
      rw [weightedCoeff_eq_zero_of_not_mem_support h f hn] at hd
      linarith
    obtain ⟨d₀, hd₀, hmx⟩ := Finset.exists_max_image _ (fun d => m.toSyn d) ⟨d, hdM⟩
    refine ⟨d₀, (Finset.mem_filter.1 hd₀).2, fun e he => hmx e (Finset.mem_filter.2 ⟨?_, he⟩)⟩
    by_contra hn
    rw [weightedCoeff_eq_zero_of_not_mem_support h f hn] at he
    linarith
  obtain ⟨a₀, ha₀, ha⟩ := hmax p hp
  obtain ⟨b₀, hb₀, hb⟩ := hmax q hq
  have hw := monomialWeight_pos r hr (a₀ + b₀)
  have key : a (MvPolynomial.coeff (a₀ + b₀) (p * q)) =
      a (MvPolynomial.coeff a₀ p * MvPolynomial.coeff b₀ q) := by
    rw [MvPolynomial.coeff_mul]
    refine h.map_sum_eq_of_lt (l := fun x => MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q)
      (k := (a₀, b₀)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
    intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine lt_of_mul_lt_mul_right ?_ hw.le
    show a (MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q) * monomialWeight r (a₀ + b₀) <
      a (MvPolynomial.coeff a₀ p * MvPolynomial.coeff b₀ q) * monomialWeight r (a₀ + b₀)
    have e1 := mul_monomialWeight_add_eq_weightedCoeff_mul (r := r) h p q x.1 x.2
    have e2 := mul_monomialWeight_add_eq_weightedCoeff_mul (r := r) h p q a₀ b₀
    rw [hx] at e1
    rw [e1, e2, ha₀, hb₀]
    have t1 := weightedCoeff_le_weightedGaussNorm h hr p x.1
    have t2 := weightedCoeff_le_weightedGaussNorm h hr q x.2
    have n1 := weightedCoeff_nonneg h hr p x.1
    by_cases c1 : weightedCoeff a r p x.1 = weightedGaussNorm a r p
    · by_cases c2 : weightedCoeff a r q x.2 = weightedGaussNorm a r q
      · exfalso
        apply hne
        have s1 := ha x.1 c1
        have s2 := hb x.2 c2
        have hs : m.toSyn x.1 + m.toSyn x.2 = m.toSyn a₀ + m.toSyn b₀ := by
          rw [← map_add, ← map_add, hx]
        have e3 : m.toSyn x.1 = m.toSyn a₀ := by
          by_contra hne'
          have hlt := add_lt_add_of_lt_of_le (lt_of_le_of_ne s1 hne') s2
          rw [hs] at hlt
          exact lt_irrefl _ hlt
        have e4 : x.1 = a₀ := m.toSyn.injective e3
        have e5 : x.2 = b₀ := by
          rw [e4] at hx
          exact add_left_cancel hx
        exact Prod.ext e4 e5
      · rw [c1]
        exact mul_lt_mul_of_pos_left (lt_of_le_of_ne t2 c2) hp
    · calc weightedCoeff a r p x.1 * weightedCoeff a r q x.2 ≤ weightedCoeff a r p x.1 * weightedGaussNorm a r q :=
            mul_le_mul_of_nonneg_left t2 n1
        _ < weightedGaussNorm a r p * weightedGaussNorm a r q := mul_lt_mul_of_pos_right (lt_of_le_of_ne t1 c1) hq
  calc weightedGaussNorm a r p * weightedGaussNorm a r q = weightedCoeff a r p a₀ * weightedCoeff a r q b₀ := by rw [ha₀, hb₀]
    _ = a (MvPolynomial.coeff (a₀ + b₀) (p * q)) * monomialWeight r (a₀ + b₀) := by
        rw [key, mul_monomialWeight_add_eq_weightedCoeff_mul h]
    _ ≤ weightedGaussNorm a r (p * q) := weightedCoeff_le_weightedGaussNorm h hr (p * q) (a₀ + b₀)

theorem weightedGaussNorm_mul (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p * q) = weightedGaussNorm a r p * weightedGaussNorm a r q := by
  apply le_antisymm (weightedGaussNorm_mul_le h hr p q)
  rcases (weightedGaussNorm_nonneg h hr p).eq_or_lt with hp | hp
  · rw [← hp, zero_mul]
    exact weightedGaussNorm_nonneg h hr _
  rcases (weightedGaussNorm_nonneg h hr q).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    exact weightedGaussNorm_nonneg h hr _
  let _ : LinearOrder ι := LinearOrder.lift' (Finite.equivFin ι) (Finite.equivFin ι).injective
  have : WellFoundedGT ι := Finite.to_wellFoundedGT
  exact le_weightedGaussNorm_mul_of_pos MonomialOrder.lex h hr p q hp hq

theorem weightedGaussNorm_one (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) : weightedGaussNorm a r (1 : MvPolynomial ι S) = 1 := by
  rw [← MvPolynomial.C_1, weightedGaussNorm_C h hr, h.one]

theorem weightedGaussNorm_pow (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (n : ℕ) :
    weightedGaussNorm a r (p ^ n) = weightedGaussNorm a r p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weightedGaussNorm_one h hr]
  | succ n ih => rw [pow_succ, weightedGaussNorm_mul h hr, ih, pow_succ]

theorem weightedGaussNorm_prod (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) {β : Type*} (s : Finset β) (f : β → MvPolynomial ι S) :
    weightedGaussNorm a r (∏ j ∈ s, f j) = ∏ j ∈ s, weightedGaussNorm a r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, weightedGaussNorm_one h hr]
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, weightedGaussNorm_mul h hr, ih]
end
end Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension
