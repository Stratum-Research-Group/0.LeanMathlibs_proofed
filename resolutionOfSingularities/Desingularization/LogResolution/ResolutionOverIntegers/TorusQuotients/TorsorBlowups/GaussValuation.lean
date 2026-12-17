import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.HomogeneousLaurentDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem gaussValuation_mul (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {x y : K'}
    (hx : x ∈ gaussPointSupport w t ht T hT) (hy : y ∈ gaussPointSupport w t ht T hT) :
    gaussValue w t ht T hT (x * y) = gaussValue w t ht T hT x * gaussValue w t ht T hT y := by
  have e := (gaussPoint w t ht T hT).mul _ hx _ hy
  rwa [gaussPoint_apply, gaussPoint_apply, gaussPoint_apply] at e

theorem gaussValuation_pow (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {x : K'}
    (hx : x ∈ gaussPointSupport w t ht T hT) (n : ℕ) : gaussValue w t ht T hT (x ^ n) = gaussValue w t ht T hT x ^ n := by
  have e := RadiusTorsor.toFun_pow (gaussPoint w t ht T hT) hx n
  rwa [gaussPoint_apply, gaussPoint_apply] at e

theorem gaussValue_zpow_eq_one (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {x : K'}
    (hx : x ∈ gaussPointSupport w t ht T hT) (h1 : gaussValue w t ht T hT x = 1) (n : ℤ) :
    x ^ n ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT (x ^ n) = 1 := by
  have hi := inv_mem_and_apply_inv_eq_one (gaussPoint w t ht T hT) hx (by rw [gaussPoint_apply]; exact h1)
  rw [gaussPoint_apply] at hi
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact ⟨pow_mem hx m, by rw [gaussValuation_pow w ht hT hx, h1, one_pow]⟩
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact ⟨pow_mem hi.1 m, by rw [gaussValuation_pow w ht hT hi.1, hi.2, one_pow]⟩

theorem gaussValuation_monomial (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {f : K} (hf : f ∈ w.R) (n : ℤ) :
    algebraMap K K' f * T ^ n ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT (algebraMap K K' f * T ^ n) = w.v f * t ^ n := by
  have h := laurentSum_mem_and_gaussValuation_eq_max (K' := K') w ht hT {n} (fun _ => f) (fun _ _ => hf)
  simp only [Finset.sum_singleton] at h
  refine ⟨h.1, le_antisymm ?_ (h.2.1 n (Finset.mem_singleton_self n))⟩
  obtain ⟨m, hm, e⟩ := h.2.2 (Finset.singleton_nonempty n)
  rw [Finset.mem_singleton.1 hm] at e
  exact e.le

theorem valuation_eq_pow_of_algebraMap_eq (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {m₁ m₂ : K} {r : ℕ} (hr : t ^ r * w.v m₂ = w.v m₁) (h₁ : IsUnitIn w.R m₁) (h₂ : IsUnitIn w.R m₂)
    {f : K} (hf : f ∈ w.R) (n : ℤ) {g : K} (hg : g ∈ w.R)
    (hgdef : algebraMap K K' g = (algebraMap K K' f * T ^ n) ^ r * (algebraMap K K' (m₂ / m₁) * T ^ r) ^ (-n)) :
    w.v g = (w.v f * t ^ n) ^ r := by
  obtain ⟨hu, hvu⟩ := gaussValue_algebraMap_div_mul_pow_eq_one w ht hT (K' := K') h₁ h₂.1 hr
  obtain ⟨hz, hvz⟩ := gaussValue_zpow_eq_one w ht hT hu hvu (-n)
  obtain ⟨hterm, hvterm⟩ := gaussValuation_monomial w ht hT (K' := K') hf n
  rw [← (gaussValue_algebraMap_of_mem w ht hT (K' := K') hg).2, hgdef, gaussValuation_mul w ht hT (pow_mem hterm r) hz, hvz, mul_one,
    gaussValuation_pow w ht hT hterm, hvterm]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem algebraMap_pow_mul_div_zpow_eq {m₁ m₂ : K} {r : ℕ} {T : K'} (hT0 : T ≠ 0) (f : K) (n : ℤ) :
    algebraMap K K' (f ^ r * (m₁ / m₂) ^ n) =
      (algebraMap K K' f * T ^ n) ^ r * (algebraMap K K' (m₂ / m₁) * T ^ r) ^ (-n) := by
  rw [map_mul, map_pow, map_zpow₀, map_div₀, map_div₀]
  have e1 : (algebraMap K K' m₂ / algebraMap K K' m₁ * T ^ r) ^ (-n) =
      (algebraMap K K' m₁ / algebraMap K K' m₂) ^ n * T ^ (-(n * r)) := by
    rw [mul_zpow, zpow_neg (algebraMap K K' m₂ / algebraMap K K' m₁), ← inv_zpow, inv_div, ← zpow_natCast T r,
      ← zpow_mul]
    congr 2; ring
  have e2 : (algebraMap K K' f * T ^ n) ^ r = algebraMap K K' f ^ r * T ^ (n * r) := by
    rw [mul_pow, ← zpow_natCast (T ^ n), ← zpow_mul]
  rw [e1, e2]
  calc algebraMap K K' f ^ r * (algebraMap K K' m₁ / algebraMap K K' m₂) ^ n
      = algebraMap K K' f ^ r * (algebraMap K K' m₁ / algebraMap K K' m₂) ^ n * (T ^ (n * r) * T ^ (-(n * r))) := by
        rw [← zpow_add₀ hT0, add_neg_cancel, zpow_zero, mul_one]
    _ = _ := by ring

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
