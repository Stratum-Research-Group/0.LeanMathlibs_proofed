import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PullbackAlongImageSet
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueSubalgebraNormality
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem pullbackAlongIsCoherentCosupported : PullbackAlongIsCoherentCosupported.{u} p := by
  intro K _ _ _ F hF m D hD W hW O hOD KH _ _ _ ρ hρ FH hFH J hJ hJc
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p
  obtain ⟨hWv, -, hMod, hπQ, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hO := (hD.1 0).2 O hOD
  have hOv : IsValuationSubalgebra O := hO.2.1.1
  have hOW' := (hiff O).2 ⟨hO.1, hO.2.2⟩
  have hpi := hI.pull_idl F.var (isOpenSubspace_self hWv) hMod.1 hJ
  have hJW : IsCoherentIdeal W (pullback F.X J) := hpi.1
  have hJWc : IsCosupportedIn W (pullback F.X J) (pullback F.X F.π) := hpi.2.1 F.π hJc
  have loc : ∀ {chart : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, chart ≤ O → ∀ S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ chart)),
      ∃ R1 ∈ spec chart, R1 ≤ O ∧ IsLocalSubalgebra S ∧ Dominates S (residueSubalgebra O ρ R1) := by
    intro chart hA0O S hS
    obtain ⟨Q, hQ, rfl⟩ := hS
    have hAB : residueSubalgebra O ρ chart ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ chart) := fun x hx =>
      Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ chart)) (A := KH) (x := ⟨x, hx⟩))
    have hl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hQ
    obtain ⟨P1, hP1, hR1O, -, hd, -⟩ := exists_isPrime_dominates_residueSubalgebra_localizationAt hρ hA0O hl (hAB.trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization _ Q))
    exact ⟨_, ⟨P1, hP1, rfl⟩, hR1O, hl, hd⟩
  refine ⟨hI.loc ?_, ?_⟩
  · intro S hS
    rw [hFH.1] at hS
    obtain ⟨chart, hA0, hA0W, hA0O, hSA⟩ := hS
    obtain ⟨T, -, hTA, -, hTe⟩ := hJW chart hA0 hA0W
    have hTO : T ⊆ O := fun t ht => hA0O (hTA ht)
    have hOA : O ∈ spec chart := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.mem_spec_of_isValuationSubalgebra hWv hA0W hOW'.1 hOv hA0O
    have hch := (hNF (residueSubalgebra_fg hA0.1 hA0O) (exists_eq_div_mem_residueSubalgebra hρ hA0O hOA)).1
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ chart), imageSet O ρ T, hch, hSA, ⟨?_, ?_⟩, ?_⟩
    · rintro z ⟨t, ht, rfl⟩
      exact Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ chart)) (A := KH)
        (x := ⟨_, apply_mem_residueSubalgebra hA0O (hTA ht)⟩))
    · intro S' hS'
      obtain ⟨R1, hR1A, hR1O, hl, hd⟩ := loc hA0O S' hS'
      exact pullbackAlong_eq_spanIn_imageSet hρ hOv hI hWv hJW (hA0W hR1A) hR1O hl hd (hTe R1 hR1A) hTO
    · have h1 : (1 : K) ∈ spanIn O T := by
        obtain ⟨-, n, hn⟩ := hJWc O hOW'.1 hOW'.2
        rwa [one_pow, hTe O hOA, spanIn_spanIn] at hn
      obtain ⟨t, ht, htu⟩ := exists_isUnitIn_of_one_mem_spanIn (isLocalSubalgebra_of_mem hWv hOW'.1) hTO h1
      refine ⟨ρ ⟨t, hTO ht⟩, ⟨⟨t, hTO ht⟩, ht, rfl⟩, fun h0 => ((hρ.2 _).1 h0) htu⟩
  · intro S hS
    have hS' := hS
    rw [hFH.1] at hS'
    obtain ⟨chart, hA0, hA0W, hA0O, hSA⟩ := hS'
    obtain ⟨T, -, hTA, -, hTe⟩ := hJW chart hA0 hA0W
    obtain ⟨Tπ, -, hTπA, -, hTπe⟩ := hπQ.1 chart hA0 hA0W
    have hTO : T ⊆ O := fun t ht => hA0O (hTA ht)
    have hTπO : Tπ ⊆ O := fun t ht => hA0O (hTπA ht)
    obtain ⟨R1, hR1A, hR1O, hl, hd⟩ := loc hA0O S hSA
    have hR1W := hA0W hR1A
    have eJ := pullbackAlong_eq_spanIn_imageSet hρ hOv hI hWv hJW hR1W hR1O hl hd (hTe R1 hR1A) hTO
    have eπ := pullbackAlong_eq_spanIn_imageSet hρ hOv hI hWv hπQ.1 hR1W hR1O hl hd (hTπe R1 hR1A) hTπO
    have hA0R1 : chart ≤ R1 := by
      obtain ⟨P1, hP1, rfl⟩ := hR1A
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization chart P1
    have hsubS : ∀ X : Set K, X ⊆ chart → imageSet O ρ X ⊆ S := by
      rintro X hX z ⟨t, ht, rfl⟩
      exact hd.1 (apply_mem_residueSubalgebra hR1O (hA0R1 (hX ht)))
    intro f hf
    rw [hFH.2.1 S hS, eπ] at hf
    have hpow : ∀ g ∈ imageSet O ρ Tπ, ∃ n : ℕ, g ^ n ∈ spanIn S (imageSet O ρ T) := by
      rintro g ⟨t, ht, rfl⟩
      have htπ : (t : K) ∈ pullback F.X F.π R1 := by
        rw [hTπe R1 hR1A]
        exact Submodule.subset_span ht
      obtain ⟨-, n, hn⟩ := hJWc R1 hR1W htπ
      rw [hTe R1 hR1A, spanIn_spanIn] at hn
      refine ⟨n, ?_⟩
      have := map_mem_spanIn_imageSet_of_mem_spanIn hR1O hd.1 hTO hn (pow_mem t.2 n)
      rwa [show (⟨(t : K) ^ n, pow_mem t.2 n⟩ : O) = t ^ n from rfl, map_pow] at this
    obtain ⟨hfS, n, hn⟩ := forall_mem_spanIn_exists_pow_mem_spanIn (hsubS T hTA) (hsubS Tπ hTπA) hpow f hf
    refine ⟨hfS, n, ?_⟩
    rw [eJ, spanIn_spanIn]
    exact hn

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
