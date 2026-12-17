import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenterIdealMinimalPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

theorem mem_span_pair_of_mem_maximalIdeal {O R : Subalgebra k K} {ρ : O →ₐ[k] KH} (hρ : IsResidueMap O ρ) (hRO : R ≤ O) [IsLocalRing R]
    (hval : ∀ z : KH, z ∈ residueSubalgebra O ρ R ∨ z⁻¹ ∈ residueSubalgebra O ρ R) {xa xb : R}
    (hker : ∀ f : R, (f : K) ∈ nonUnitsIn O ↔ f ∈ Ideal.span {xa})
    (hsq : xb ∉ Ideal.span {xa} ⊔ maximalIdeal R ^ 2) :
    ∀ y ∈ maximalIdeal R, y ∈ Ideal.span {xa, xb} := by
  let ρR : R →+* KH := ρ.toRingHom.comp (Subalgebra.inclusion hRO).toRingHom
  have hρR : ∀ f : R, ρR f = ρ ⟨f, hRO f.2⟩ := fun f => rfl
  have hk0 : ∀ f : R, ρR f = 0 ↔ f ∈ Ideal.span {xa} := fun f => by
    rw [hρR, ← hker f]
    constructor
    · intro h
      exact ⟨hRO f.2, (hρ.2 _).1 h⟩
    · intro h
      exact (hρ.2 _).2 h.2
  have hsub : Ideal.span {xa} ≤ Ideal.span {xa, xb} := Ideal.span_mono (by simp)
  have hxb : xb ∈ Ideal.span {xa, xb} := Ideal.subset_span (by simp)
  have hmemS : ∀ z ∈ residueSubalgebra O ρ R, ∃ v : R, ρR v = z := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := ResidueMapOnSubring.mem_residueSubalgebra.1 hz
    exact ⟨⟨x, hx⟩, rfl⟩
  intro y hy
  by_cases hy0 : ρR y = 0
  · exact hsub ((hk0 y).1 hy0)
  have hb0 : ρR xb ≠ 0 := fun h => hsq (Ideal.mem_sup_left ((hk0 xb).1 h))
  rcases hval (ρR y / ρR xb) with h | h
  · obtain ⟨v, hv⟩ := hmemS _ h
    have hw : y - v * xb ∈ Ideal.span {xa} :=
      (hk0 _).1 (by rw [map_sub, map_mul, hv, div_mul_cancel₀ _ hb0, sub_self])
    have e : y = (y - v * xb) + v * xb := by ring
    rw [e]
    exact Ideal.add_mem _ (hsub hw) (Ideal.mul_mem_left _ _ hxb)
  · rw [inv_div] at h
    obtain ⟨z, hz⟩ := hmemS _ h
    have hw : xb - z * y ∈ Ideal.span {xa} :=
      (hk0 _).1 (by rw [map_sub, map_mul, hz, div_mul_cancel₀ _ hy0, sub_self])
    by_cases hzm : z ∈ maximalIdeal R
    · exfalso
      apply hsq
      have e : xb = (xb - z * y) + z * y := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hw)
        (Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul hzm hy))
    · have hzu : IsUnit z := by
        by_contra hc
        exact hzm ((mem_maximalIdeal z).2 hc)
      obtain ⟨zi, hzi⟩ := hzu.exists_left_inv
      have hzy : z * y ∈ Ideal.span {xa, xb} := by
        have e : z * y = xb - (xb - z * y) := by ring
        rw [e]
        exact Ideal.sub_mem _ hxb (hsub hw)
      have e : y = zi * (z * y) := by rw [← mul_assoc, hzi, one_mul]
      rw [e]
      exact Ideal.mul_mem_left _ _ hzy

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
