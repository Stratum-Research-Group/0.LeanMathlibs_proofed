import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CenteredValuations
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a / b) := by
  refine ⟨?_, div_ne_zero ha.2.1 hb.2.1, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.1 ha.2.2

theorem toFun_eq_of_gaussValue_eq_of_le (w u : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {r : ℕ} (hr0 : 0 < r)
    {m₁ m₂ : K} (h1w : IsUnitIn w.R m₁) (h2w : IsUnitIn w.R m₂) (h1u : IsUnitIn u.R m₁) (h2u : IsUnitIn u.R m₂)
    (hrw : t ^ r * w.v m₂ = w.v m₁) (hru : t ^ r * u.v m₂ = u.v m₁) {w' u' : LocalSeminorm k K'}
    (hkw : ∀ x ∈ w'.R, x ∈ gaussPointSupport w t ht T hT ∧ w'.v x = gaussValue w t ht T hT x)
    (hku : ∀ x ∈ u'.R, x ∈ gaussPointSupport u t ht T hT ∧ u'.v x = gaussValue u t ht T hT x)
    {Rw Ru : Subalgebra k K'} (hcw : w'.IsCentredAt Rw) (hcu : u'.IsCentredAt Ru) (hle : Rw ≤ Ru) {g e : K'} {f : K} {b : ℤ}
    (hg : g ∈ Rw) (he : IsUnitIn Rw e) (hgeq : g = e * algebraMap K K' f * T ^ b)
    (hH : u.v (f ^ r * (m₁ / m₂) ^ b) = w.v (f ^ r * (m₁ / m₂) ^ b)) : u'.v g = w'.v g := by
  have hT0 : T ≠ 0 := ne_zero_of_transcendental hT
  set h := algebraMap K K' f * T ^ b with hhd
  have hh : h = g * e⁻¹ := by rw [hgeq, hhd, eq_mul_inv_iff_mul_eq₀ he.2.1]; ring
  have hhRw : h ∈ Rw := hh ▸ mul_mem hg he.2.2
  have hhw : h ∈ w'.R := hcw.1 hhRw
  have hhu : h ∈ u'.R := hcu.1 (hle hhRw)
  have heu : IsUnitIn Ru e := ⟨hle he.1, he.2.1, hle he.2.2⟩
  have hvw : w'.v g = w'.v h := by
    rw [hgeq, mul_assoc, w'.mul _ (hcw.1 he.1) _ hhw, toFun_eq_one_of_isCentredAt_of_isUnitIn hcw he, one_mul]
  have hvu : u'.v g = u'.v h := by
    rw [hgeq, mul_assoc, u'.mul _ (hcu.1 heu.1) _ hhu, toFun_eq_one_of_isCentredAt_of_isUnitIn hcu heu, one_mul]
  have hfR : ∀ x : LocalSeminorm k K, (h ∈ gaussPointSupport x t ht T hT) → f ∈ x.R := by
    intro x hx
    apply mem_point_of_algebraMap_mem_gaussPointSupport x ht hT
    have e1 : algebraMap K K' f = h * T ^ (-b) := by
      rw [hhd, mul_assoc, ← zpow_add₀ hT0, add_neg_cancel, zpow_zero, mul_one]
    rw [e1]
    exact mul_mem hx (LastWeightHomogeneity.zpow_mem_of_inv_mem (gaussValue_generator x ht hT).1 (gaussValue_generator_inv x ht hT).1 _)
  have hfw := hfR w (hkw h hhw).1
  have hfu := hfR u (hku h hhu).1
  have hHw : f ^ r * (m₁ / m₂) ^ b ∈ w.R :=
    mul_mem (pow_mem hfw r) (ExtendedGrading.isUnitIn_zpow (isUnitIn_div h1w h2w) b).1
  have hHu : f ^ r * (m₁ / m₂) ^ b ∈ u.R :=
    mul_mem (pow_mem hfu r) (ExtendedGrading.isUnitIn_zpow (isUnitIn_div h1u h2u) b).1
  have ew := valuation_eq_pow_of_algebraMap_eq w ht hT hrw h1w h2w hfw b hHw (algebraMap_pow_mul_div_zpow_eq hT0 f b)
  have eu := valuation_eq_pow_of_algebraMap_eq u ht hT hru h1u h2u hfu b hHu (algebraMap_pow_mul_div_zpow_eq hT0 f b)
  rw [hvw, hvu, (hkw h hhw).2, (hku h hhu).2, (gaussValuation_monomial w ht hT hfw b).2, (gaussValuation_monomial u ht hT hfu b).2]
  rw [hH, ew] at eu
  exact ((pow_left_inj₀ (mul_nonneg (u.nonneg _) (zpow_nonneg ht.le _))
    (mul_nonneg (w.nonneg _) (zpow_nonneg ht.le _)) hr0.ne').1 eu.symm)

theorem pow_mul_div_zpow_mem_boundaryMonoid {π₀ : IdealSheaf k K} {π' : IdealSheaf k K'} {Rc : Subalgebra k K} {Rw : Subalgebra k K'} {T : K'} (hT0 : T ≠ 0)
    {m₁ m₂ : K} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) {r : ℕ}
    (hdown : ∀ f : K, algebraMap K K' f ∈ Rw ↔ f ∈ Rc) (hπ : ∀ x ∈ π₀ Rc, algebraMap K K' x ∈ π' Rw)
    (hπRc : π₀ Rc ⊆ Rc) (hτ : algebraMap K K' (m₂ / m₁) * T ^ r ∈ Rw)
    (hτi : (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ ∈ Rw) {g e : K'} {f : K} {b : ℤ} (hgM : g ∈ boundaryMonoid π' Rw)
    (he : IsUnitIn Rw e) (hgeq : g = e * algebraMap K K' f * T ^ b) : f ^ r * (m₁ / m₂) ^ b ∈ boundaryMonoid π₀ Rc := by
  set τ := algebraMap K K' (m₂ / m₁) * T ^ r with hτd
  set X := algebraMap K K' f * T ^ b with hXd
  have hup : algebraMap K K' (f ^ r * (m₁ / m₂) ^ b) = X ^ r * τ ^ (-b) := algebraMap_pow_mul_div_zpow_eq hT0 f b
  have hXR : X ∈ Rw := by
    have hX : X = g * e⁻¹ := by rw [hgeq, hXd, eq_mul_inv_iff_mul_eq₀ he.2.1]; ring
    rw [hX]
    exact mul_mem hgM.1 he.2.2
  have hf0 : f ≠ 0 := by
    intro h
    apply hgM.2.1
    rw [hgeq, h, map_zero, mul_zero, zero_mul]
  have hX0 : X ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 hf0) (zpow_ne_zero _ hT0)
  have hτ0 : τ ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 (div_ne_zero h₂ h₁)) (pow_ne_zero _ hT0)
  have hH0 : f ^ r * (m₁ / m₂) ^ b ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hf0) (zpow_ne_zero _ (div_ne_zero h₁ h₂))
  refine ⟨(hdown _).1 (hup ▸ mul_mem (pow_mem hXR r) (LastWeightHomogeneity.zpow_mem_of_inv_mem hτ hτi _)), hH0,
    fun x hx => ⟨hπRc hx, ?_⟩⟩
  obtain ⟨-, n, hn⟩ := hgM.2.2 (hπ x hx)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  have hc' : (c : K') * g = algebraMap K K' x ^ n := hc
  refine ⟨n * r, ?_⟩
  set H := f ^ r * (m₁ / m₂) ^ b with hHd
  have hgX : g = e * X := by rw [hgeq, hXd, mul_assoc]
  have hq : x ^ (n * r) / H ∈ Rc := by
    apply (hdown _).1
    have e2 : algebraMap K K' (x ^ (n * r) / H) = ((c : K') * e) ^ r * τ ^ b := by
      rw [map_div₀, map_pow, pow_mul, ← hc', hgX, hup, zpow_neg]
      rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hX0) (inv_ne_zero (zpow_ne_zero _ hτ0)))]
      have hτb : τ ^ b * (τ ^ b)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ hτ0)
      linear_combination (-((c : K') * e) ^ r * X ^ r) * hτb
    rw [e2]
    exact mul_mem (pow_mem (mul_mem c.2 he.1) r) (LastWeightHomogeneity.zpow_mem_of_inv_mem hτ hτi b)
  refine Submodule.mem_span_singleton.2 ⟨⟨_, hq⟩, ?_⟩
  show x ^ (n * r) / H * H = x ^ (n * r)
  exact div_mul_cancel₀ _ hH0

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
