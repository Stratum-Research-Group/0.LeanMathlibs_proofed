import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FrobeniusTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureTheorem
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing

namespace FiniteIntegralClosureOfFiniteType

theorem charZero_of_surjective_of_natCast_ne_zero (p : ℕ) [hp : Fact p.Prime] {A D : Type u} [CommRing A] [IsLocalRing A] [CommRing D]
    [IsDomain D] [Algebra A D] [CharP (ResidueField A) p] (hD : Function.Surjective (algebraMap A D))
    (hpD : (p : D) ≠ 0) : CharZero D := by
  have hpm : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast]; exact CharP.cast_eq_zero _ p
  have hpu : ¬ IsUnit (p : D) := by
    rintro ⟨u, hu⟩
    obtain ⟨z, hz⟩ := hD (↑u⁻¹ : D)
    have h1 : algebraMap A D (1 - (p : A) * z) = 0 := by
      rw [map_sub, map_one, map_mul, map_natCast, hz, ← hu, Units.mul_inv, sub_self]
    have h2 : IsUnit (1 - (p : A) * z) := by
      by_contra h
      have hm : 1 - (p : A) * z ∈ maximalIdeal A := (mem_maximalIdeal _).mpr h
      have : (1 : A) ∈ maximalIdeal A := by
        have := (maximalIdeal A).add_mem hm ((maximalIdeal A).mul_mem_right z hpm)
        simp at this
      exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have := h2.map (algebraMap A D)
    rw [h1] at this
    exact not_isUnit_zero this
  rcases CharP.char_is_prime_or_zero D (ringChar D) with hℓ | hℓ
  · exfalso
    have hℓ0 : ((ringChar D : ℕ) : D) = 0 := ringChar.Nat.cast_ringChar
    by_cases he : ringChar D = p
    · exact hpD (he ▸ hℓ0)
    · have hc : Nat.Coprime (ringChar D) p := (Nat.coprime_primes hℓ hp.out).mpr he
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hc
      have := congrArg (fun x : ℤ => (x : D)) hab
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hℓ0, mul_zero, zero_add] at this
      exact hpu (IsUnit.of_mul_eq_one (b : D) (by rw [mul_comm]; exact this))
  · exact (CharP.ringChar_zero_iff_CharZero (R := D)).mp hℓ

end FiniteIntegralClosureOfFiniteType

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType in
theorem completeDomainFiniteOverNormal_of_cohenStructureTheorem (hCoh : CohenStructureTheorem.{u}) (hNN : NoetherNormalizationComplete.{u})
    (hNorm : MvPowerSeriesIntegrallyClosed.{u}) (hFF : MvPowerSeriesFrobeniusFinite.{u}) : CompleteDomainFiniteOverNormal.{u} := by
  intro p _ A _ _ _ hA _ hF D _ _ _ hD
  obtain ⟨m, O, _, _, _, hCo, φ, hφ⟩ := hCoh p A hA hF
  have hψ : Function.Surjective ((algebraMap A D).comp φ) := hD.comp hφ
  obtain ⟨h0, hp⟩ := hNN p (ResidueField A) O hCo m D ((algebraMap A D).comp φ) hψ
  by_cases hpD : (p : D) = 0
  · obtain ⟨n, g, hg, hgf⟩ := hp hpD
    have : CharP (ResidueField O) p := charP_residueField_of_isCohenRing hCo
    obtain ⟨e⟩ := hCo.res
    have hFO : IsFrobeniusFinite p (ResidueField O) := CohenStructureTheorem.isFrobeniusFinite_of_ringEquiv e.symm hF
    have : IsDomain (MvPowerSeries (Fin n) (ResidueField O)) := NoZeroDivisors.to_isDomain _
    have : CharP (MvPowerSeries (Fin n) (ResidueField O)) p :=
      charP_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective p
    have : IsIntegrallyClosed (MvPowerSeries (Fin n) (ResidueField O)) := hNorm _ n
    exact ⟨MvPowerSeries (Fin n) (ResidueField O), inferInstance, inferInstance, inferInstance, inferInstance,
      g.toAlgebra, hg, hgf, Or.inr ⟨inferInstance, hFF p _ hFO n⟩⟩
  · obtain ⟨n, g, hg, hgf⟩ := h0 hpD
    have : CharZero D := charZero_of_surjective_of_natCast_ne_zero p hD hpD
    have : IsDomain (MvPowerSeries (Fin n) O) := NoZeroDivisors.to_isDomain _
    have : IsIntegrallyClosed (MvPowerSeries (Fin n) O) := hNorm O n
    have hc : CharZero (MvPowerSeries (Fin n) O) :=
      ⟨fun a b h => Nat.cast_injective (R := D) (by simpa only [map_natCast] using congrArg g h)⟩
    exact ⟨MvPowerSeries (Fin n) O, inferInstance, inferInstance, inferInstance, inferInstance,
      g.toAlgebra, hg, hgf, Or.inl hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
