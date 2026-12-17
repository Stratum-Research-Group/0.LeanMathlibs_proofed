import Foliation.Curves.GlobalStep.IteratesOfScaledDerivation

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [Desingularization.PerfectBaseField k] [CharZero k]

theorem imageInExtension_mono {A R : Subalgebra k K} (h : A ≤ R) : imageInExtension (L := L) A ≤ imageInExtension R := fun y hy => by
  obtain ⟨a, ha, rfl⟩ := mem_imageInExtension.1 hy; exact mem_imageInExtension.2 ⟨a, h ha, rfl⟩

theorem imageInExtension_le_integralClosure {A : Subalgebra k K} {A' : Subalgebra k L} (hA' : ∀ x, x ∈ A' ↔ IsIntegral A x) :
    imageInExtension A ≤ A' := fun y hy => by
  obtain ⟨a, ha, rfl⟩ := mem_imageInExtension.1 hy
  rw [hA']
  have : algebraMap K L a = algebraMap A L ⟨a, ha⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem derivPowers_pow_eq_zero_or_multiple {A : Subalgebra k K} {A' : Subalgebra k L} (hA' : ∀ x, x ∈ A' ↔ IsIntegral A x)
    {θ : Derivation k L L} (hθ : ∀ x ∈ A', θ x ∈ A') {η : L} (hη : η ∈ A') {m : ℕ} (hm : 0 < m)
    {rY rX : ℕ} (fY : Fin rY → K) (fX : Fin rX → K) (hfX : ∀ i, fX i ∈ spanIn A (Set.range fY))
    {O3 : Subalgebra k L} (hO3 : IsValuationSubalgebra O3) (hle : imageInExtension A ≤ O3) (j : ℕ) (i : Fin rX) :
    ((⇑(η • θ))^[j] (algebraMap K L (fX i))) ^ m = 0 ∨
      ∃ j' ≤ j, ∃ i' : Fin rY, ∃ c ∈ O3,
        ((⇑(η • θ))^[j] (algebraMap K L (fX i))) ^ m = c ^ m * ((⇑θ)^[j'] (algebraMap K L (fY i'))) ^ m := by
  have hA'O : A' ≤ O3 := fun y hy => mem_valuationRing_of_isIntegral hO3 hle ((hA' y).1 hy)
  have hx : algebraMap K L (fX i) ∈ Submodule.span A' (Set.range (fun i' => algebraMap K L (fY i'))) := by
    have := algebraMap_mem_span_of_mem_spanIn (imageInExtension_le_integralClosure hA') (hfX i)
    rwa [← Set.range_comp] at this
  have hy := smul_derivation_iterate_mem_span hθ hη _ hx j
  rcases isValuationSubalgebra_mem_span_eq_zero_or_multiple hO3 hA'O hy with h0 | ⟨s, ⟨j', hj', i', rfl⟩, c, hc, hcs⟩
  · left; rw [h0, zero_pow hm.ne']
  · right; exact ⟨j', hj', i', c, hc, by rw [hcs, mul_pow]⟩

theorem derivPowers_integral_of_sameField (D : Derivation k K K) {A R : Subalgebra k K} (hAR : A ≤ R)
    {A' : Subalgebra k L} (hA' : ∀ x, x ∈ A' ↔ IsIntegral A x)
    {θ : Derivation k L L} (hθ : ∀ x ∈ A', θ x ∈ A') {m : ℕ} (hm : 0 < m)
    {lY GY : K} (hGY : GY ≠ 0) {gY : L} (hgY : gY ^ m = algebraMap K L GY)
    (hθe : ∀ a : K, θ (algebraMap K L a) = gY⁻¹ * algebraMap K L (lY * D a))
    {lX GX : K} (hGX : GX ≠ 0) {gX : L} (hgX : gX ^ m = algebraMap K L GX) {η : L} (hη : η ∈ A')
    (hθXe : ∀ a : K, (η • θ) (algebraMap K L a) = gX⁻¹ * algebraMap K L (lX * D a))
    {rY rX : ℕ} (fY : Fin rY → K) (fX : Fin rX → K) (hfX : ∀ i, fX i ∈ spanIn A (Set.range fY))
    (i0 : Fin rY) (n : ℕ) :
    iteratePowerSet D lX GX m n fX ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (iteratePowerSet D lY GY m n fY) := by
  rintro x ⟨j, hj, i, rfl⟩
  apply mem_icl_of_forall_isValuationSubalgebra_extension (L := L) (iteratePowerSet_finite D lY GY m n fY)
  intro O3 hO3 hle
  have hleA := le_trans (imageInExtension_mono hAR) hle
  rw [algebraMap_scaledIterate_pow D lX GX m hm gX hgX hGX (η • θ) hθXe (fX i) j]
  rcases derivPowers_pow_eq_zero_or_multiple hA' hθ hη hm fY fX hfX hO3 hleA j i with h0 | ⟨j', hj', i', c, hc, he⟩
  · exact ⟨_, ⟨0, Nat.zero_le _, i0, rfl⟩, 0, O3.zero_mem, by rw [h0, zero_mul]⟩
  · refine ⟨_, ⟨j', le_trans hj' hj, i', rfl⟩, c ^ m, O3.pow_mem hc m, ?_⟩
    rw [he, algebraMap_scaledIterate_pow D lY GY m hm gY hgY hGY θ hθe (fY i') j']

end
end Foliation.Curves.GlobalStep
