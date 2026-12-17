import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueSubalgebraNormalizedClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementIn
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem residueSubalgebra_fg {A : Subalgebra k K} (hA : A.FG) (hAO : A ≤ O) : (residueSubalgebra O ρ A).FG := by
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ O.val Subtype.val_injective
  convert hA using 1
  ext z
  simp only [Subalgebra.mem_map, Subalgebra.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hz
    exact ⟨⟨z, hAO hz⟩, hz, rfl⟩

theorem exists_eq_div_of_mem_residueSubalgebra_localizationAt {A : Subalgebra k K} (hAO : A ≤ O) {P : Ideal A} (hP : P.IsPrime) (hRO : localizationAt A P ≤ O)
    {z : KH} (hz : z ∈ residueSubalgebra O ρ (localizationAt A P)) :
    ∃ a s : A, s ∉ P ∧ IsUnitIn (localizationAt A P) (s : K) ∧ IsUnitIn O (s : K) ∧ z = ρ ⟨a, hAO a.2⟩ * (ρ ⟨s, hAO s.2⟩)⁻¹ := by
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
  have hx' : (x : K) ∈ localizationAt A P := hx
  obtain ⟨a, s, hs, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).1 hx'
  have hsR : IsUnitIn (localizationAt A P) (s : K) :=
    ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P s.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.coe_ne_zero_of_not_mem hs,
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).2 ⟨1, s, hs, by simp⟩⟩
  have hsO : IsUnitIn O (s : K) := ⟨hAO s.2, hsR.2.1, hRO hsR.2.2⟩
  have hxe : x = ⟨(a : K) / s, by rw [← e]; exact x.2⟩ := Subtype.ext e
  exact ⟨a, s, hs, hsR, hsO, by rw [hxe, map_div_of_isUnitIn (hAO a.2) hsO]⟩

theorem exists_prime_localizationAt_eq_residueSubalgebra (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O) {P : Ideal A} (hP : P.IsPrime)
    (hRO : localizationAt A P ≤ O) {B : Subalgebra k KH} (hAB : residueSubalgebra O ρ A ≤ B) (hBR : B ≤ residueSubalgebra O ρ (localizationAt A P)) :
    ∃ Q : Ideal B, Q.IsPrime ∧ localizationAt B Q = residueSubalgebra O ρ (localizationAt A P) := by
  have hlR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hP
  have hlS := isLocalSubalgebra_residueSubalgebra hρ hRO hlR
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hlS
  let f : B →ₐ[k] residueSubalgebra O ρ (localizationAt A P) := Subalgebra.inclusion hBR
  let Q : Ideal B := (IsLocalRing.maximalIdeal _).comap f
  have hQc : ∀ b : B, b ∈ Q ↔ ¬ IsUnitIn (residueSubalgebra O ρ (localizationAt A P)) (b : KH) := by
    intro b
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isUnitIn_coe_iff_isUnit (f b)]
    rfl
  have hQ : Q.IsPrime := Ideal.IsPrime.comap f
  refine ⟨Q, hQ, le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.dominates_localization hBR hQ hQc).1 ?_⟩
  intro z hz
  obtain ⟨a, s, -, hsR, -, rfl⟩ := exists_eq_div_of_mem_residueSubalgebra_localizationAt hAO hP hRO hz
  have haB : ρ ⟨a, hAO a.2⟩ ∈ B := hAB (apply_mem_residueSubalgebra hAO a.2)
  have hsB : ρ ⟨s, hAO s.2⟩ ∈ B := hAB (apply_mem_residueSubalgebra hAO s.2)
  have hsQ : (⟨_, hsB⟩ : B) ∉ Q := by
    rw [hQc, not_not]
    exact (isUnitIn_residueSubalgebra_iff hρ hRO hlR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P s.2)).2 hsR
  rw [← div_eq_mul_inv]
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hQ).2 ⟨⟨_, haB⟩, ⟨_, hsB⟩, hsQ, rfl⟩

theorem exists_prime_of_mem_spec_residueSubalgebra (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O) {S : Subalgebra k KH}
    (hS : S ∈ spec (residueSubalgebra O ρ A)) : ∃ P : Ideal A, P.IsPrime ∧ localizationAt A P ≤ O ∧ S = residueSubalgebra O ρ (localizationAt A P) := by
  obtain ⟨Q, hQ, rfl⟩ := hS
  have hl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hQ
  obtain ⟨P, hP, hRO, hle, hdom, hPc⟩ := exists_isPrime_dominates_residueSubalgebra_localizationAt hρ hAO hl (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization _ Q)
  refine ⟨P, hP, hRO, le_antisymm ?_ hle⟩
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hQ).1 hz
  obtain ⟨a', ha', ea⟩ := Subalgebra.mem_map.1 a.2
  obtain ⟨b', hb', eb⟩ := Subalgebra.mem_map.1 b.2
  have hbu : IsUnitIn (localizationAt (residueSubalgebra O ρ A) Q) (b : KH) :=
    ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization _ Q b.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.coe_ne_zero_of_not_mem hb,
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hQ).2 ⟨1, b, hb, by simp⟩⟩
  have hbP : (⟨b', hb'⟩ : A) ∉ P := by
    rw [hPc, not_not]
    have e2 : ρ ⟨(b' : K), hAO hb'⟩ = (b : KH) := eb
    rw [e2]
    exact hbu
  have hbO : IsUnitIn O (b' : K) := isUnitIn_of_apply_ne_zero hρ.2 (by rw [eb]; exact hbu.2.1)
  have hbR : IsUnitIn (localizationAt A P) (b' : K) :=
    ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P hb', hbO.2.1,
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).2 ⟨1, ⟨b', hb'⟩, hbP, by simp⟩⟩
  have ha'R : (a' : K) ∈ localizationAt A P := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P ha'
  have hq : (a' : K) * (b' : K)⁻¹ ∈ localizationAt A P := mul_mem ha'R hbR.2.2
  have hqO : (a' : K) * (b' : K)⁻¹ ∈ O := hRO hq
  have e3 : ρ ⟨_, hqO⟩ = (a : KH) / b := by
    have : (⟨(a' : K) * (b' : K)⁻¹, hqO⟩ : O) = a' * ⟨(b' : K)⁻¹, hbO.2.2⟩ := rfl
    rw [this, map_mul, apply_inv hbO, ← ea, ← eb, div_eq_mul_inv]
  rw [← e3]
  exact apply_mem_residueSubalgebra hRO hq

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
