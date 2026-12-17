import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open IsLocalRing

theorem charP_residueField_of_isCohenRing {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] {O : Type u} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (hO : IsCohenRing p κ O) : CharP (ResidueField O) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have hm : (p : O) ∈ maximalIdeal O := hO.maxl ▸ Ideal.mem_span_singleton_self _
  rw [← map_natCast (residue O)]
  exact (residue_eq_zero_iff _).2 hm

theorem charZero_of_isCohenRing {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] {O : Type u} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (hO : IsCohenRing p κ O) : CharZero O := by
  have := charP_residueField_of_isCohenRing hO
  obtain ⟨q, hq⟩ := CharP.exists O
  rcases CharP.char_is_prime_or_zero O q with hqp | hq0
  · exfalso
    have h0 : (q : ResidueField O) = 0 := by
      rw [← map_natCast (residue O), CharP.cast_eq_zero O q, map_zero]
    have hdvd : p ∣ q := (CharP.cast_eq_zero_iff (ResidueField O) p q).1 h0
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hqp).1 hdvd
    subst hpq
    apply IsDiscreteValuationRing.not_a_field O
    rw [hO.maxl, CharP.cast_eq_zero O p, Ideal.span_singleton_eq_bot]
  · subst hq0
    exact CharP.charP_to_charZero O

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
