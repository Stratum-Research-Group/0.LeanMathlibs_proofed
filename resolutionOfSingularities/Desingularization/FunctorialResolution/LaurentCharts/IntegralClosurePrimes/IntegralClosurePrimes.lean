import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
namespace Desingularization.FunctorialResolution.LaurentCharts.IntegralClosurePrimes.IntegralClosurePrimes
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.IntegralClosurePrimes.mem_prime_of_mem_integralClosure {S : Subalgebra A (FractionRing A)} (P' : Ideal S) [P'.IsPrime] {J : Ideal A}
    {y : FractionRing A}
    (hJ : ∀ c ∈ J, ∃ h : algebraMap A (FractionRing A) c * y⁻¹ ∈ S, (⟨_, h⟩ : S) ∈ P') {b : A}
    (hb : b ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J)
    (hz : algebraMap A (FractionRing A) b * y⁻¹ ∈ S) : (⟨_, hz⟩ : S) ∈ P' := by
  have hpow : ∀ i : ℕ, ∀ c ∈ J ^ (i + 1),
      ∃ h : algebraMap A (FractionRing A) c * (y ^ (i + 1))⁻¹ ∈ S, (⟨_, h⟩ : S) ∈ P' := by
    intro i
    induction i with
    | zero => intro c hc; rw [zero_add, pow_one] at hc ⊢; exact hJ c hc
    | succ i ih =>
      intro c hc
      rw [pow_succ] at hc
      refine Submodule.mul_induction_on hc (fun x hx z hz => ?_) (fun x z hx hz => ?_)
      · obtain ⟨h1, h1P⟩ := ih x hx
        obtain ⟨h2, h2P⟩ := hJ z hz
        have e : algebraMap A (FractionRing A) (x * z) * (y ^ (i + 1 + 1))⁻¹ =
            (algebraMap A (FractionRing A) x * (y ^ (i + 1))⁻¹) *
              (algebraMap A (FractionRing A) z * y⁻¹) := by
          rw [map_mul, pow_succ _ (i + 1), mul_inv]; ring
        refine ⟨e ▸ S.mul_mem h1 h2, ?_⟩
        have : (⟨algebraMap A (FractionRing A) (x * z) * (y ^ (i + 1 + 1))⁻¹,
            e ▸ S.mul_mem h1 h2⟩ : S) = (⟨_, h1⟩ : S) * ⟨_, h2⟩ := Subtype.ext e
        rw [this]; exact P'.mul_mem_left _ h2P
      · obtain ⟨h1, h1P⟩ := hx
        obtain ⟨h2, h2P⟩ := hz
        have e : algebraMap A (FractionRing A) (x + z) * (y ^ (i + 1 + 1))⁻¹ =
            algebraMap A (FractionRing A) x * (y ^ (i + 1 + 1))⁻¹ +
              algebraMap A (FractionRing A) z * (y ^ (i + 1 + 1))⁻¹ := by
          rw [map_add, add_mul]
        refine ⟨e ▸ S.add_mem h1 h2, ?_⟩
        have : (⟨algebraMap A (FractionRing A) (x + z) * (y ^ (i + 1 + 1))⁻¹,
            e ▸ S.add_mem h1 h2⟩ : S) = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext e
        rw [this]; exact P'.add_mem h1P h2P
  obtain ⟨n, c, hc, heq⟩ := _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integral_of_mem_integralClosureSet J b hb
  set z : S := ⟨_, hz⟩
  have hterm : ∀ i ∈ Finset.range n,
      ∃ h : algebraMap A (FractionRing A) (c (n - i)) * (y ^ (n - i))⁻¹ ∈ S, (⟨_, h⟩ : S) ∈ P' := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    have h' := hpow k (c (n - i)) (by rw [← hk]; exact hc (n - i))
    rw [← hk] at h'
    exact h'
  choose hmem hP using hterm
  have key : (z : FractionRing A) ^ n =
      -∑ i ∈ (Finset.range n).attach,
        (algebraMap A (FractionRing A) (c (n - i.1)) * (y ^ (n - i.1))⁻¹) *
          (z : FractionRing A) ^ i.1 := by
    have h1 := congrArg (fun t => algebraMap A (FractionRing A) t * (y ^ n)⁻¹) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, zero_mul, add_mul, Finset.sum_mul] at h1
    rw [eq_neg_iff_add_eq_zero,
      Finset.sum_attach (Finset.range n) (fun i => algebraMap A (FractionRing A) (c (n - i)) *
        (y ^ (n - i))⁻¹ * (z : FractionRing A) ^ i)]
    refine Eq.trans ?_ h1
    congr 1
    · show (algebraMap A (FractionRing A) b * y⁻¹) ^ n =
        algebraMap A (FractionRing A) b ^ n * (y ^ n)⁻¹
      rw [mul_pow, inv_pow]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := (Finset.mem_range.1 hi).le
      show algebraMap A (FractionRing A) (c (n - i)) * (y ^ (n - i))⁻¹ *
          (algebraMap A (FractionRing A) b * y⁻¹) ^ i =
        algebraMap A (FractionRing A) (c (n - i)) * algebraMap A (FractionRing A) b ^ i * (y ^ n)⁻¹
      rw [mul_pow, inv_pow, show y ^ n = y ^ (n - i) * y ^ i by
        rw [← pow_add, Nat.sub_add_cancel hi'], mul_inv]
      ring
  have hzn : z ^ n ∈ P' := by
    have e : z ^ n = -∑ i ∈ (Finset.range n).attach, (⟨_, hmem i.1 i.2⟩ : S) * z ^ i.1 := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum,
        MulMemClass.coe_mul]
      exact key
    rw [e]
    exact P'.neg_mem (P'.sum_mem fun i _ => P'.mul_mem_right _ (hP i.1 i.2))
  exact (‹P'.IsPrime›).mem_of_pow_mem n hzn

end

end Desingularization.FunctorialResolution.LaurentCharts.IntegralClosurePrimes.IntegralClosurePrimes
