import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueImageIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem map_div_of_isUnitIn {a s : K} (ha : a ∈ O) (hs : IsUnitIn O s) (h : a / s ∈ O) :
    ρ ⟨a / s, h⟩ = ρ ⟨a, ha⟩ * (ρ ⟨s, hs.1⟩)⁻¹ := by
  have hs' : IsUnitIn O (((⟨s, hs.1⟩ : O) : K)) := hs
  have e : (⟨a / s, h⟩ : O) = ⟨a, ha⟩ * ⟨s⁻¹, hs.2.2⟩ := Subtype.ext (by simp [div_eq_mul_inv])
  rw [e, map_mul, ← apply_inv hs']

theorem isLocalSubalgebra_residueSubalgebra (hρ : IsResidueMap O ρ) {R : Subalgebra k K} (hRO : R ≤ O) (hl : IsLocalSubalgebra R) : IsLocalSubalgebra (residueSubalgebra O ρ R) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
  have hx' : (x : K) ∈ R := hx
  rcases hl _ hx' with h | h
  · exact Or.inl ((isUnitIn_residueSubalgebra_iff hρ hRO hl hx').2 h)
  · right
    have h1 : (1 : K) - x ∈ R := sub_mem (one_mem _) hx'
    have := (isUnitIn_residueSubalgebra_iff hρ hRO hl h1).2 h
    have e : ρ ⟨(1 : K) - x, hRO h1⟩ = 1 - ρ x := by
      rw [show (⟨(1 : K) - x, hRO h1⟩ : O) = 1 - x from Subtype.ext (by simp), map_sub, map_one]
    rwa [e] at this

theorem exists_isNormalAffineChart_localizationAt {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ W ∧ ∃ P : Ideal A, P.IsPrime ∧ R = localizationAt A P := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  obtain ⟨A, hAs, P, hP, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hR'
  refine ⟨A, hs A hAs, fun R' hR' => ?_, P, hP, rfl⟩
  rw [hWs]; simp only [Set.mem_iUnion, exists_prop]; exact ⟨A, hAs, hR'⟩

theorem residueSubalgebra_mem_normalizedClosure (hρ : IsResidueMap O ρ) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W)
    (hRO : R ≤ O) (hN : IsNormal (residueSubalgebra O ρ R)) : residueSubalgebra O ρ R ∈ normalizedClosure W O ρ := by
  obtain ⟨A, hA, hAW, P, hP, rfl⟩ := exists_isNormalAffineChart_localizationAt hW hR
  have hlR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hP
  have hAO : A ≤ O := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P).trans hRO
  have hAR : residueSubalgebra O ρ A ≤ residueSubalgebra O ρ (localizationAt A P) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
    exact Subalgebra.mem_map.2 ⟨y, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P hy, rfl⟩
  have hBR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A) ≤ residueSubalgebra O ρ (localizationAt A P) :=
    Algebra.adjoin_le fun z hz => hN z (isIntegral_of_le hAR hz)
  have hlS := isLocalSubalgebra_residueSubalgebra hρ hRO hlR
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hlS
  let f : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A) →ₐ[k] residueSubalgebra O ρ (localizationAt A P) := Subalgebra.inclusion hBR
  let Q : Ideal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) := (IsLocalRing.maximalIdeal _).comap f
  have hQc : ∀ b : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A), b ∈ Q ↔ ¬ IsUnitIn (residueSubalgebra O ρ (localizationAt A P)) (b : KH) := by
    intro b
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isUnitIn_coe_iff_isUnit (f b)]
    rfl
  have hQ : Q.IsPrime := Ideal.IsPrime.comap f
  have hle := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.dominates_localization hBR hQ hQc).1
  have hge : residueSubalgebra O ρ (localizationAt A P) ≤ localizationAt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) Q := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
    have hx' : (x : K) ∈ localizationAt A P := hx
    obtain ⟨a, s, hs, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).1 hx'
    have hsR : IsUnitIn (localizationAt A P) (s : K) :=
      ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P s.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.coe_ne_zero_of_not_mem hs,
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).2 ⟨1, s, hs, by simp⟩⟩
    have hsO : IsUnitIn O (s : K) := ⟨hAO s.2, hsR.2.1, hRO hsR.2.2⟩
    have hxe : x = ⟨(a : K) / s, by rw [← e]; exact x.2⟩ := Subtype.ext e
    have hρx : ρ x = ρ ⟨a, hAO a.2⟩ * (ρ ⟨s, hAO s.2⟩)⁻¹ := by rw [hxe, map_div_of_isUnitIn (hAO a.2) hsO]
    have haB : ρ ⟨a, hAO a.2⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A) :=
      Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ A)) (A := KH)
        (x := ⟨_, apply_mem_residueSubalgebra hAO a.2⟩))
    have hsB : ρ ⟨s, hAO s.2⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A) :=
      Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ A)) (A := KH)
        (x := ⟨_, apply_mem_residueSubalgebra hAO s.2⟩))
    have hsQ : (⟨_, hsB⟩ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) ∉ Q := by
      rw [hQc, not_not]
      exact (isUnitIn_residueSubalgebra_iff hρ hRO hlR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P s.2)).2 hsR
    rw [hρx, ← div_eq_mul_inv]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hQ).2 ⟨⟨_, haB⟩, ⟨_, hsB⟩, hsQ, rfl⟩
  exact ⟨A, hA, hAW, hAO, Q, hQ, le_antisymm hge hle⟩

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem pullbackAlong_residueSubalgebra_eq_spanIn_singleton (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IdealSheafAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W)
    {JW : IdealSheaf k K} (hJW : IsCoherentIdeal W JW) {R : Subalgebra k K} (hR : R ∈ W) (hRO : R ≤ O) {g : K}
    (hg : JW R = spanIn R {g}) (hgO : g ∈ O) :
    pullbackAlong W O ρ JW (residueSubalgebra O ρ R) = spanIn (residueSubalgebra O ρ R) {ρ ⟨g, hgO⟩} := by
  have hlR := isLocalSubalgebra_of_mem hW hR
  have hlS := isLocalSubalgebra_residueSubalgebra hρ hRO hlR
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hlS
  obtain ⟨V, hV, hVd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates (residueSubalgebra O ρ R)
  have hgJ : g ∈ JW R := by rw [hg]; exact Submodule.subset_span rfl
  apply le_antisymm
  · unfold pullbackAlong spanIn
    apply SetLike.coe_subset_coe.2
    apply Submodule.span_le.2
    rintro z ⟨x, RY, hRY, hRYO, hxJ, hall, rfl⟩
    have hresY : residueSubalgebra O ρ RY ≤ residueSubalgebra O ρ R := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
      exact hall y hy
    have hle : RY ≤ R := le_of_residueSubalgebra_le_of_dominates hρ hO hW hRY hR hRYO hRO hlR hV (hresY.trans hVd.1) hVd
    have hxR : (x : K) ∈ spanIn R {g} := by
      rw [← hg, hI.gen hW hJW hRY hR hle]; exact Submodule.subset_span hxJ
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hxR
    have hrO : (r : K) ∈ O := hRO r.2
    have e : x = ⟨r, hrO⟩ * ⟨g, hgO⟩ := Subtype.ext (by rw [← hr]; rfl)
    have hρr : ρ ⟨r, hrO⟩ ∈ residueSubalgebra O ρ R := apply_mem_residueSubalgebra hRO r.2
    have : ρ x = (⟨ρ ⟨r, hrO⟩, hρr⟩ : residueSubalgebra O ρ R) • ρ ⟨g, hgO⟩ := by
      rw [e, map_mul]; rfl
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · unfold pullbackAlong spanIn
    apply SetLike.coe_subset_coe.2
    apply Submodule.span_le.2
    rintro z rfl
    exact Submodule.subset_span ⟨⟨g, hgO⟩, R, hR, hRO, hgJ, fun y hy => apply_mem_residueSubalgebra hRO hy, rfl⟩

end
