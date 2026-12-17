import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.DominationOfValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.PreimageResidueSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PreimageLocalSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem isValuationSubalgebra_preimageResidueSubalgebra (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) {V : Subalgebra k KH} (hV : IsValuationSubalgebra V) :
    IsValuationSubalgebra (preimageResidueSubalgebra O ρ V) := by
  intro z
  by_cases hz : z ∈ O
  · by_cases h0 : ρ ⟨z, hz⟩ = 0
    · left
      exact mem_preimageResidueSubalgebra_of_apply_mem (x := ⟨z, hz⟩) (by rw [h0]; exact zero_mem V)
    rcases hV (ρ ⟨z, hz⟩) with h | h
    · exact Or.inl (mem_preimageResidueSubalgebra_of_apply_mem h)
    · have hu := isUnitIn_of_apply_ne_zero hρ.2 h0
      right
      exact mem_preimageResidueSubalgebra_of_apply_mem (x := ⟨z⁻¹, hu.2.2⟩) (by rw [apply_inv hu]; exact h)
  · have hzi : z⁻¹ ∈ O := (hO z).resolve_left hz
    have hn : ¬ IsUnitIn O (z⁻¹) := fun h => hz (by simpa using h.2.2)
    have h0 : ρ ⟨z⁻¹, hzi⟩ = 0 := (hρ.2 _).2 hn
    right
    exact mem_preimageResidueSubalgebra_of_apply_mem (x := ⟨z⁻¹, hzi⟩) (by rw [h0]; exact zero_mem V)

theorem preimageResidueSubalgebra_mono {S V : Subalgebra k KH} (h : S ≤ V) : preimageResidueSubalgebra O ρ S ≤ preimageResidueSubalgebra O ρ V := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_preimageResidueSubalgebra.1 hz
  exact mem_preimageResidueSubalgebra_of_apply_mem (h hx)

theorem dominates_preimageResidueSubalgebra (hρ : IsResidueMap O ρ) {S V : Subalgebra k KH} (h : Dominates V S) :
    Dominates (preimageResidueSubalgebra O ρ V) (preimageResidueSubalgebra O ρ S) := by
  refine ⟨preimageResidueSubalgebra_mono h.1, ?_⟩
  rintro z ⟨hz, hn⟩
  refine ⟨preimageResidueSubalgebra_mono h.1 hz, ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_preimageResidueSubalgebra.1 hz
  rintro ⟨-, hx0, hxi⟩
  obtain ⟨y, hyV, hy⟩ := mem_preimageResidueSubalgebra.1 hxi
  have hxy : ρ x * ρ y = 1 := by
    rw [← map_mul, show x * y = 1 from Subtype.ext (by simp [hy, mul_inv_cancel₀ hx0]), map_one]
  have hS : ¬ IsUnitIn S (ρ x) := fun hu => hn (isUnitIn_preimageResidueSubalgebra hρ.2 hu)
  have hV : IsUnitIn V (ρ x) := ⟨h.1 hx, left_ne_zero_of_mul_eq_one hxy, by
    rw [inv_eq_of_mul_eq_one_right hxy]; exact hyV⟩
  exact (h.2 ⟨hx, hS⟩).2 hV

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isLocalSubalgebra_of_isValuationSubalgebra {V : Subalgebra k K} (hV : IsValuationSubalgebra V) : IsLocalSubalgebra V := by
  intro x hx
  by_cases h0 : x = 0
  · right
    subst h0
    simp only [sub_zero]
    exact ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩
  by_cases h1 : 1 - x = 0
  · left
    rw [← sub_eq_zero.1 h1]
    exact ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩
  rcases hV ((1 - x) / x) with h | h
  · left
    have e : (1 - x) / x + 1 = x⁻¹ := by rw [div_add_one h0, sub_add_cancel, one_div]
    exact ⟨hx, h0, e ▸ add_mem h (one_mem _)⟩
  · right
    rw [inv_div] at h
    have e : x / (1 - x) + 1 = (1 - x)⁻¹ := by
      rw [div_add_one h1, show x + (1 - x) = 1 by ring, one_div]
    exact ⟨sub_mem (one_mem _) hx, h1, e ▸ add_mem h (one_mem _)⟩

theorem exists_isPrime_dominates_localizationAt {V A : Subalgebra k K} (hV : IsValuationSubalgebra V) (hAV : A ≤ V) :
    ∃ q : Ideal A, q.IsPrime ∧ Dominates V (localizationAt A q) ∧ ∀ a : A, a ∈ q ↔ ¬ IsUnitIn V (a : K) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isLocalRing_of_isLocalSubalgebra (isLocalSubalgebra_of_isValuationSubalgebra hV)
  let f : A →ₐ[k] V := Subalgebra.inclusion hAV
  let q : Ideal A := (IsLocalRing.maximalIdeal V).comap f
  have hq : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn V (a : K) := by
    intro a
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_iff_isUnit (f a)]
    rfl
  have hqp : q.IsPrime := Ideal.IsPrime.comap f
  exact ⟨q, hqp, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.dominates_localization hAV hqp hq, hq⟩

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem apply_mem_residueSubalgebra {R : Subalgebra k K} (hRO : R ≤ O) {z : K} (hz : z ∈ R) :
    ρ ⟨z, hRO hz⟩ ∈ residueSubalgebra O ρ R :=
  Subalgebra.mem_map.2 ⟨⟨z, hRO hz⟩, hz, rfl⟩

theorem le_of_residueSubalgebra_le_of_dominates (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) {W : PointSpace k K} (hW : IsNormalVariety W)
    {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ W) (h₂ : R₂ ∈ W) (h₁O : R₁ ≤ O) (h₂O : R₂ ≤ O) (hl₂ : IsLocalSubalgebra R₂)
    {V : Subalgebra k KH} (hV : IsValuationSubalgebra V) (h₁V : residueSubalgebra O ρ R₁ ≤ V) (h₂V : Dominates V (residueSubalgebra O ρ R₂)) :
    R₁ ≤ R₂ := by
  have hV' : IsValuationSubalgebra (preimageResidueSubalgebra O ρ V) := isValuationSubalgebra_preimageResidueSubalgebra hρ hO hV
  have hd₂ : Dominates (preimageResidueSubalgebra O ρ V) R₂ :=
    dominates_trans (dominates_preimageResidueSubalgebra hρ h₂V) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage.dominates_preimageResidueSubalgebra hρ.2 h₂O hl₂ rfl)
  have h₁V' : R₁ ≤ preimageResidueSubalgebra O ρ V := fun z hz => mem_preimageResidueSubalgebra_of_apply_mem (x := ⟨z, h₁O hz⟩) (h₁V (apply_mem_residueSubalgebra h₁O hz))
  obtain ⟨⟨s, -, -, -, hWs⟩, hsep⟩ := hW
  have h₁' := h₁
  rw [hWs] at h₁'
  obtain ⟨A, hAs, P, hP, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h₁'
  have hAV : A ≤ preimageResidueSubalgebra O ρ V := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P).trans h₁V'
  obtain ⟨q, hq, hdq, hqc⟩ := exists_isPrime_dominates_localizationAt hV' hAV
  have h₃ : localizationAt A q ∈ W := by
    rw [hWs]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨A, hAs, q, hq, rfl⟩
  have hle : localizationAt A P ≤ localizationAt A q := by
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).1 hz
    have hb0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.coe_ne_zero_of_not_mem hb
    have hbi : (b : K)⁻¹ ∈ localizationAt A P := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).2 ⟨1, b, hb, by simp⟩
    have hbq : b ∉ q := by
      rw [hqc, not_not]
      exact ⟨hAV b.2, hb0, h₁V' hbi⟩
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hq).2 ⟨a, b, hbq, rfl⟩
  rw [hsep _ h₂ _ h₃ _ hV' hd₂ hdq]
  exact hle

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem isUnitIn_mul {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem exists_isPrime_dominates_residueSubalgebra_localizationAt (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O) {S : Subalgebra k KH} (hS : IsLocalSubalgebra S)
    (hAS : residueSubalgebra O ρ A ≤ S) :
    ∃ P : Ideal A, P.IsPrime ∧ localizationAt A P ≤ O ∧ residueSubalgebra O ρ (localizationAt A P) ≤ S ∧
      Dominates S (residueSubalgebra O ρ (localizationAt A P)) ∧ ∀ a : A, a ∈ P ↔ ¬ IsUnitIn S (ρ ⟨a, hAO a.2⟩) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hS
  let ψ : A →ₐ[k] S := (ρ.comp (Subalgebra.inclusion hAO)).codRestrict S (fun a => hAS (apply_mem_residueSubalgebra hAO a.2))
  let P : Ideal A := (IsLocalRing.maximalIdeal S).comap ψ
  have hPc : ∀ a : A, a ∈ P ↔ ¬ IsUnitIn S (ρ ⟨a, hAO a.2⟩) := by
    intro a
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isUnitIn_coe_iff_isUnit (ψ a)]
    rfl
  have hP : P.IsPrime := Ideal.IsPrime.comap ψ
  have hu : ∀ b : A, b ∉ P → IsUnitIn S (ρ ⟨b, hAO b.2⟩) ∧ IsUnitIn O (b : K) := fun b hb => by
    have h1 : IsUnitIn S (ρ ⟨b, hAO b.2⟩) := by
      rw [hPc, not_not] at hb
      exact hb
    exact ⟨h1, isUnitIn_of_apply_ne_zero hρ.2 h1.2.1⟩
  have hRO : localizationAt A P ≤ O := by
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).1 hz
    rw [div_eq_mul_inv]
    exact mul_mem (hAO a.2) (hu b hb).2.2.2
  have key : ∀ x : O, (x : K) ∈ localizationAt A P → ∃ a b : A, b ∉ P ∧ (x : K) = a / b ∧
      ρ x = ρ ⟨a, hAO a.2⟩ * (ρ ⟨b, hAO b.2⟩)⁻¹ := by
    intro x hx
    obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).1 hx
    have hbO := (hu b hb).2
    have ex : x = ⟨a, hAO a.2⟩ * ⟨(b : K)⁻¹, hbO.2.2⟩ := Subtype.ext (by simp [e, div_eq_mul_inv])
    refine ⟨a, b, hb, e, ?_⟩
    have hbO' : IsUnitIn O (((⟨b, hAO b.2⟩ : O) : K)) := hbO
    rw [ex, map_mul, ← apply_inv hbO']
  have hle : residueSubalgebra O ρ (localizationAt A P) ≤ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
    obtain ⟨a, b, hb, -, e⟩ := key x hx
    rw [e]
    exact mul_mem (hAS (apply_mem_residueSubalgebra hAO a.2)) (hu b hb).1.2.2
  refine ⟨P, hP, hRO, hle, ⟨hle, ?_⟩, hPc⟩
  rintro z ⟨hz, hn⟩
  refine ⟨hle hz, fun hzu => hn ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
  obtain ⟨a, b, hb, ex, e⟩ := key x hx
  have ha : a ∉ P := by
    rw [hPc, not_not]
    have h2 := isUnitIn_mul hzu (hu b hb).1
    rwa [e, mul_assoc, inv_mul_cancel₀ (hu b hb).1.2.1, mul_one] at h2
  have hxu : IsUnitIn (localizationAt A P) (x : K) := by
    rw [ex]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_div_localization_iff hP a b hb).2 ha
  have hxO : IsUnitIn O (x : K) := ⟨x.2, hxu.2.1, hRO hxu.2.2⟩
  refine ⟨hz, hzu.2.1, ?_⟩
  rw [← apply_inv hxO]
  exact apply_mem_residueSubalgebra hRO hxu.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
