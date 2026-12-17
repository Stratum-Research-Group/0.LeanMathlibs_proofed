import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.GaussValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem gaussValue_zero (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) : gaussValue w t ht T hT 0 = 0 := by
  have h := RadiusTorsor.toFun_zero (gaussPoint w t ht T hT)
  rwa [gaussPoint_apply] at h

theorem gaussValue_eq_one_of_gaussValue_eq_one (w u : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {A₀ : Subalgebra k K}
    {m₁ m₂ : K} {r : ℕ} (hr0 : 0 < r) (hA0w : A₀ ≤ w.R) (hA0u : A₀ ≤ u.R)
    (h1w : IsUnitIn w.R m₁) (h2w : IsUnitIn w.R m₂) (h1u : IsUnitIn u.R m₁) (h2u : IsUnitIn u.R m₂)
    (hrw : t ^ r * w.v m₂ = w.v m₁) (hru : t ^ r * u.v m₂ = u.v m₁) (C : Subalgebra k K')
    (hdec : ∀ b ∈ C, ∃ (S : Finset ℤ) (F : ℤ → K), b = ∑ n ∈ S, algebraMap K K' (F n) * T ^ n ∧
      ∀ n ∈ S, algebraMap K K' (F n) * T ^ n ∈ C)
    (hCw : ∀ c ∈ C, c ∈ gaussPointSupport w t ht T hT) (hCu : ∀ c ∈ C, c ∈ gaussPointSupport u t ht T hT ∧ gaussValue u t ht T hT c ≤ 1)
    (hτ : algebraMap K K' (m₂ / m₁) * T ^ r ∈ C) (hτi : (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ ∈ C)
    (hA0 : ∀ f : K, algebraMap K K' f ∈ C → f ∈ A₀) (hunit : ∀ g ∈ A₀, w.v g = 1 → u.v g = 1)
    {b : K'} (hb : b ∈ C) (h1 : gaussValue w t ht T hT b = 1) : gaussValue u t ht T hT b = 1 := by
  obtain ⟨S, F, hbS, hS⟩ := hdec b hb
  have hT0 : T ≠ 0 := ne_zero_of_transcendental hT
  have hdown : ∀ x : LocalSeminorm k K, (∀ c ∈ C, c ∈ gaussPointSupport x t ht T hT) → ∀ n ∈ S, F n ∈ x.R := by
    intro x hx n hn
    apply mem_point_of_algebraMap_mem_gaussPointSupport x ht hT
    have e : algebraMap K K' (F n) = (algebraMap K K' (F n) * T ^ n) * T ^ (-n) := by
      rw [mul_assoc, ← zpow_add₀ hT0, add_neg_cancel, zpow_zero, mul_one]
    rw [e]
    exact mul_mem (hx _ (hS n hn)) (LastWeightHomogeneity.zpow_mem_of_inv_mem (gaussValue_generator x ht hT).1 (gaussValue_generator_inv x ht hT).1 _)
  have hFw := hdown w hCw
  have hFu := hdown u (fun c hc => (hCu c hc).1)
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hbS, h, Finset.sum_empty, gaussValue_zero] at h1
    exact zero_ne_one h1
  rw [hbS] at h1 hb ⊢
  obtain ⟨n, hn, hvn⟩ := (laurentSum_mem_and_gaussValuation_eq_max w ht hT S F hFw).2.2 hne
  rw [h1] at hvn
  have hgC : algebraMap K K' (F n ^ r * (m₁ / m₂) ^ n) ∈ C := by
    rw [algebraMap_pow_mul_div_zpow_eq hT0]
    exact mul_mem (pow_mem (hS n hn) r) (LastWeightHomogeneity.zpow_mem_of_inv_mem hτ hτi (-n))
  have hgA := hA0 _ hgC
  have hgw := valuation_eq_pow_of_algebraMap_eq w ht hT hrw h1w h2w (hFw n hn) n (hA0w hgA) (algebraMap_pow_mul_div_zpow_eq hT0 _ _)
  have hgu := valuation_eq_pow_of_algebraMap_eq u ht hT hru h1u h2u (hFu n hn) n (hA0u hgA) (algebraMap_pow_mul_div_zpow_eq hT0 _ _)
  have h1u' : u.v (F n ^ r * (m₁ / m₂) ^ n) = 1 := hunit _ hgA (by rw [hgw, ← hvn, one_pow])
  rw [hgu] at h1u'
  have hn1 : u.v (F n) * t ^ n = 1 :=
    (pow_eq_one_iff_of_nonneg (mul_nonneg (u.nonneg _) (zpow_nonneg ht.le _)) hr0.ne').1 h1u'
  refine le_antisymm (hCu _ hb).2 ?_
  rw [← hn1]
  exact (laurentSum_mem_and_gaussValuation_eq_max u ht hT S F hFu).2.1 n hn

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
