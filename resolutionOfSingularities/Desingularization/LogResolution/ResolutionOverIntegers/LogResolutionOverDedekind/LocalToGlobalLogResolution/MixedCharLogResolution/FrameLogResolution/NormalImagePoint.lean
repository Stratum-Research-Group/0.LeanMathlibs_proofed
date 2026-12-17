import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryEquationNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

section
variable {Λ K KH : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  [Field KH] [Algebra Λ KH]

theorem isNormal_imagePoint (hb : ChartAxioms Λ) {R O : Subalgebra Λ K} (hRpt : IsChartPoint R) (hRO : R ≤ O) (hOsp : O ∈ spec R)
    (hO : IsValuationSubalgebra O) {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (hπ : spanIn R πR ⊆ nonUnitsIn O)
    (ρ : O →ₐ[Λ] KH) (hρ : IsResidueMap O ρ) : IsNormal (imagePoint O ρ R) := by
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hRpt
  haveI := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hRpt
  obtain ⟨i, hxi⟩ := exists_boundaryEquation_mem_nonUnitsIn hRO C hS hπ
  set f := MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) with hfdef
  have hf := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS
  have hspan := MonomialDegreeIdeal.span_maximalIdealGenerators C hS
  haveI : IsRegularLocalRing R := MonomialDegreeIdeal.isRegularLocalRing f hf hspan C.dim
  have hli := MonomialDegreeIdeal.linearIndependent_toCotangent f hf hspan C.dim
  set xi : R := f (Sum.inl i) with hxidef
  have hxiK : (xi : K) = C.boundaryEquation i := rfl
  have hsq := IsRegularLocalRing.notMem_maximalIdeal_sq f hf hli (Sum.inl i)
  have hprime : (Ideal.span {xi}).IsPrime := IsRegularLocalRing.isPrime_span_singleton f hf hli (Sum.inl i)
  haveI : IsRegularLocalRing (R ⧸ Ideal.span {xi}) := IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton (hf _) hsq
  haveI := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (R ⧸ Ideal.span {xi})
  have hx0 : C.boundaryEquation i ≠ 0 := (C.e i).ne_zero
  have hloc := (hb.spec_iff.1 hOsp).2
  have memI : ∀ y : R, y ∈ Ideal.span {xi} ↔ ∃ a : R, (y : K) = a * C.boundaryEquation i := by
    intro y
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, h⟩; exact ⟨a, Subtype.ext h.symm⟩
  have claimA : ∀ y : R, (y : K) / C.boundaryEquation i ∈ O → y ∈ Ideal.span {xi} := by
    intro y hy
    obtain ⟨c, hc, s, hs, hsU, he⟩ := hloc.2 _ hy
    have hs0 : s ≠ 0 := hsU.2.1
    have hK : s * (y : K) = C.boundaryEquation i * c := by
      field_simp at he; linear_combination he
    have hR : (⟨s, hs⟩ : R) * y ∈ Ideal.span {xi} := by
      rw [memI]; exact ⟨⟨c, hc⟩, by rw [Subalgebra.coe_mul]; simp only; rw [hK, mul_comm]⟩
    rcases hprime.mem_or_mem hR with h | h
    · exfalso
      obtain ⟨a, ha⟩ := (memI _).1 h
      have : s ∈ nonUnitsIn O := by
        simp only at ha
        rw [ha, mul_comm]; exact mul_mem_nonUnitsIn hxi (hRO a.2)
      exact this.2 hsU
    · exact h
  have claimB : ∀ z : R, (z : K) ∈ nonUnitsIn O → (z : K) / C.boundaryEquation i ∈ O := by
    intro z hz
    rcases hO ((z : K) / C.boundaryEquation i) with h | h
    · exact h
    by_cases hz0 : (z : K) = 0
    · rw [hz0, zero_div]; exact O.zero_mem
    rw [inv_div] at h
    obtain ⟨c, hc, s, hs, hsU, he⟩ := hloc.2 _ h
    have hs0 : s ≠ 0 := hsU.2.1
    have hK : C.boundaryEquation i * s = (z : K) * c := by
      field_simp at he; linear_combination he
    have hR : z * ⟨c, hc⟩ ∈ Ideal.span {xi} := by
      rw [memI]; exact ⟨⟨s, hs⟩, by rw [Subalgebra.coe_mul]; simp only; rw [← hK, mul_comm]⟩
    rcases hprime.mem_or_mem hR with h' | h'
    · obtain ⟨a, ha⟩ := (memI _).1 h'
      rw [ha, mul_div_assoc, div_self hx0, mul_one]; exact hRO a.2
    · exfalso
      obtain ⟨a, ha⟩ := (memI _).1 h'
      simp only at ha
      have hsz : s = (z : K) * a := by
        rw [ha] at hK
        have := mul_left_cancel₀ hx0 (show C.boundaryEquation i * s = C.boundaryEquation i * ((z : K) * a) by rw [hK]; ring)
        exact this
      have : s ∈ nonUnitsIn O := by rw [hsz]; exact mul_mem_nonUnitsIn hz (hRO a.2)
      exact this.2 hsU
  let ψ : R →+* imagePoint O ρ R := RingHom.codRestrict
    ((ρ.toRingHom).comp (Subalgebra.inclusion hRO).toRingHom) (imagePoint O ρ R)
    (fun z => ⟨Subalgebra.inclusion hRO z, z.2, rfl⟩)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  have hker : RingHom.ker ψ = Ideal.span {xi} := by
    ext z
    rw [RingHom.mem_ker]
    have e0 : ψ z = 0 ↔ ρ (Subalgebra.inclusion hRO z) = 0 := by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
    rw [e0, hρ.2]
    constructor
    · intro h
      exact claimA z (claimB z ⟨hRO z.2, h⟩)
    · intro h hU
      obtain ⟨a, ha⟩ := (memI _).1 h
      have : (z : K) ∈ nonUnitsIn O := by rw [ha, mul_comm]; exact mul_mem_nonUnitsIn hxi (hRO a.2)
      exact this.2 hU
  let e : (R ⧸ Ideal.span {xi}) ≃+* imagePoint O ρ R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  haveI : IsIntegrallyClosed (imagePoint O ρ R) := IsIntegrallyClosed.of_equiv e
  have hfrac := isFractionRing_imagePoint hb hρ.2 hρ.1 hRO hOsp
  haveI : IsFractionRing (imagePoint O ρ R) KH := IsFractionRing.of_field (R := imagePoint O ρ R) (K := KH) fun z => by
    obtain ⟨a, ha, b, hb', -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb'⟩, rfl⟩
  intro x hx
  obtain ⟨y, hy⟩ := ((isIntegrallyClosed_iff KH).1 ‹_›) hx
  rw [← hy]; exact y.2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback
