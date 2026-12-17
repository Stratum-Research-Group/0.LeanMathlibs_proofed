import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MinimalPrimeCoefficients

open MvPowerSeries in
theorem coeff_mem_of_mem_minimalPrimes {A : Type*} [CommRing A] {σ : Type} [Finite σ] (ψ : A →+* MvPowerSeries σ A)
    (h0 : ∀ f, constantCoeff (ψ f) = f) (I : Ideal A) (hI : ∀ f ∈ I, ∀ d, coeff d (ψ f) ∈ I)
    (P : Ideal A) (hP : P ∈ I.minimalPrimes) : ∀ f ∈ P, ∀ d, coeff d (ψ f) ∈ P := by
  have : P.IsPrime := hP.1.1
  let ψ' : A →+* MvPowerSeries σ (A ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp ψ
  have hc : ∀ x d, coeff d (ψ' x) = Ideal.Quotient.mk P (coeff d (ψ x)) := fun x d => by
    simp only [ψ', RingHom.comp_apply, coeff_map]
  have : IsDomain (MvPowerSeries σ (A ⧸ P)) := NoZeroDivisors.to_isDomain _
  have hker : RingHom.ker ψ' = P := by
    have hJ : (RingHom.ker ψ').IsPrime := RingHom.ker_isPrime ψ'
    have hIleKer : I ≤ RingHom.ker ψ' := by
      intro x hx
      rw [RingHom.mem_ker]
      ext d
      rw [hc, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hP.1.2 (hI x hx d)
    have hJP : RingHom.ker ψ' ≤ P := by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have h1 := congrArg (coeff 0) hx
      rw [hc, map_zero, coeff_zero_eq_constantCoeff_apply, h0,
        Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    exact le_antisymm hJP (hP.2 ⟨hJ, hIleKer⟩ hJP)
  intro f hf d
  have h2 : ψ' f = 0 := by rw [← RingHom.mem_ker, hker]; exact hf
  have h3 := congrArg (coeff d) h2
  rw [hc, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h3
  exact h3

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MinimalPrimeCoefficients
