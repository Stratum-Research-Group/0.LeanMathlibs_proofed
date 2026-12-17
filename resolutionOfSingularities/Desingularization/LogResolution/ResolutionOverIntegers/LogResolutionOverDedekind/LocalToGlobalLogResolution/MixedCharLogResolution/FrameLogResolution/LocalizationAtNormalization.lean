import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupOfBlowupCenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.Conductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mem_ideal_span_of_mem_spanIn {N : Subalgebra k K} {G : Set K} (hG : G ⊆ N) {z : K} (hz : z ∈ spanIn N G) :
    ∃ w : N, w ∈ Ideal.span (((↑) : N → K) ⁻¹' G) ∧ (w : K) = z := by
  unfold spanIn at hz
  rw [SetLike.mem_coe] at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨⟨x, hG hx⟩, Ideal.subset_span hx, rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨w1, h1, e1⟩ := hx
    obtain ⟨w2, h2, e2⟩ := hy
    exact ⟨w1 + w2, add_mem h1 h2, by simp [e1, e2]⟩
  | smul r x _ hx =>
    obtain ⟨w, hw, e⟩ := hx
    exact ⟨r * w, Ideal.mul_mem_left _ r hw, by rw [← e]; rfl⟩

theorem coe_mem_spanIn_of_mem_ideal_span {N : Subalgebra k K} {G : Set K} {w : N} (hw : w ∈ Ideal.span (((↑) : N → K) ⁻¹' G)) :
    (w : K) ∈ spanIn N G := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem (Submodule.span N G)
  | add x y _ _ hx hy =>
    show ((x + y : N) : K) ∈ (Submodule.span N G : Set K)
    rw [Subalgebra.coe_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    show ((r * x : N) : K) ∈ (Submodule.span N G : Set K)
    exact Submodule.smul_mem _ r hx

theorem exists_pow_mem_spanIn_of_localizationAt (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {N : Subalgebra k K} {G : Set K} (hG : G ⊆ N) {x : K} (hx : x ∈ N)
    (hloc : ∀ M : Ideal N, M.IsMaximal → ∃ n : ℕ, x ^ n ∈ spanIn (localizationAt N M) G) :
    ∃ n : ℕ, x ^ n ∈ spanIn N G := by
  suffices h : (⟨x, hx⟩ : N) ∈ (Ideal.span (((↑) : N → K) ⁻¹' G)).radical by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by simpa using coe_mem_spanIn_of_mem_ideal_span hn⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨haP, hP⟩
  by_contra hxP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨n, hn⟩ := hloc M hM
  have hl : IsLocalizationOf N (localizationAt N M) := (hb.spec_iff.1 ⟨M, hM.isPrime, rfl⟩).2
  obtain ⟨b, hbN, hbu, hbx⟩ := (hb.span_loc hl).1 hn
  obtain ⟨w, hw, hwe⟩ := exists_mem_ideal_span_of_mem_spanIn hG hbx
  have hwe' : w = ⟨b, hbN⟩ * ⟨x, hx⟩ ^ n := Subtype.ext (by simp [hwe])
  have hwP : w ∈ P := haP hw
  rw [hwe'] at hwP
  rcases hP.mem_or_mem hwP with h1 | h1
  · exact ((NormalizedBlowupHypotheses.LocalSubalgebra.mem_iff_not_isUnitIn_localizationAt hM.isPrime ⟨b, hbN⟩).1 (hPM h1)) hbu
  · exact hxP (hP.mem_of_pow_mem n h1)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_localizationAt_normalization_of_isMaximal (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (M : Ideal (normalization S)) (hM : M.IsMaximal) :
    Dominates (localizationAt (normalization S) M) S := by
  have hSN : S ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization S
  have hNormLeLocalization : normalization S ≤ localizationAt (normalization S) M := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec ⟨M, hM.isPrime, rfl⟩
  refine ⟨hSN.trans hNormLeLocalization, fun x hx => ?_⟩
  let f : S →+* normalization S := (Subalgebra.inclusion hSN).toRingHom
  have hf : f.IsIntegral := fun y => by
    obtain ⟨q, hq, hq0⟩ := ConductorOfNormalization.isIntegral_of_mem_normalization y.2
    refine ⟨q, hq, Subtype.val_injective ?_⟩
    have e : ((Polynomial.eval₂ f y q : normalization S) : K) =
        (normalization S).val.toRingHom (Polynomial.eval₂ f y q) := rfl
    rw [e, Polynomial.hom_eval₂]
    exact hq0
  have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f hf M
  have : IsLocalRing S := hb.loc_iff.1 hS
  have heq := IsLocalRing.eq_maximalIdeal hmax
  have hxm : (⟨x, hx.1⟩ : S) ∈ IsLocalRing.maximalIdeal S := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hx.2 ((hb.isU_iff _).2 hu)
  rw [← heq, Ideal.mem_comap] at hxm
  exact ⟨hNormLeLocalization (hSN hx.1), (NormalizedBlowupHypotheses.LocalSubalgebra.mem_iff_not_isUnitIn_localizationAt hM.isPrime _).1 hxm⟩

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem exists_isUnitIn_mul_mem_normalization_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    (hS : S ∈ spec (residueSubalgebra h.O h.ρ A)) : ∀ y ∈ normalization S, ∃ s ∈ residueSubalgebra h.O h.ρ A, IsUnitIn S s ∧
      s * y ∈ normalization (residueSubalgebra h.O h.ρ A) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hB0 : residueSubalgebra h.O h.ρ A ≤ normalization (residueSubalgebra h.O h.ρ A) := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, hu, hi⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hb hS hx
    exact ⟨s, hs, hu, Algebra.subset_adjoin hi⟩
  | algebraMap c =>
    exact ⟨1, one_mem _, ⟨one_mem _, one_ne_zero, by simp⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨s1, hs1, hu1, h1⟩ := hx
    obtain ⟨s2, hs2, hu2, h2⟩ := hy
    refine ⟨s1 * s2, mul_mem hs1 hs2, NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul hu1 hu2, ?_⟩
    have e : s1 * s2 * (x + y) = s2 * (s1 * x) + s1 * (s2 * y) := by ring
    rw [e]
    exact add_mem (mul_mem (hB0 hs2) h1) (mul_mem (hB0 hs1) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨s1, hs1, hu1, h1⟩ := hx
    obtain ⟨s2, hs2, hu2, h2⟩ := hy
    refine ⟨s1 * s2, mul_mem hs1 hs2, NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul hu1 hu2, ?_⟩
    have e : s1 * s2 * (x * y) = (s1 * x) * (s2 * y) := by ring
    rw [e]
    exact mul_mem h1 h2

theorem localizationAt_normalization_mem_spec {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    (hS : S ∈ spec (residueSubalgebra h.O h.ρ A)) (P : Ideal (normalization S)) (hP : P.IsPrime) :
    localizationAt (normalization S) P ∈ spec (normalization (residueSubalgebra h.O h.ρ A)) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hsp := hb.spec_iff.1 (show localizationAt (normalization S) P ∈ spec (normalization S) from ⟨P, hP, rfl⟩)
  have hSN : S ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization S
  have hNormLeLocalization := hsp.2.1
  refine hb.spec_iff.2 ⟨hsp.1, (NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hS)).trans hNormLeLocalization, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hbN, hu, rfl⟩ := hsp.2.2 x hx
  obtain ⟨sa, hsa, hua, ha'⟩ := exists_isUnitIn_mul_mem_normalization_residueSubalgebra h hS a ha
  obtain ⟨sb, hsb, hub, hb'⟩ := exists_isUnitIn_mul_mem_normalization_residueSubalgebra h hS b hbN
  have hB0 : residueSubalgebra h.O h.ρ A ≤ normalization (residueSubalgebra h.O h.ρ A) := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _
  refine ⟨sb * (sa * a), mul_mem (hB0 hsb) ha', sa * (sb * b), mul_mem (hB0 hsa) hb', ?_, ?_⟩
  · exact NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul (NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono (hSN.trans hNormLeLocalization) hua)
      (NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul (NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono (hSN.trans hNormLeLocalization) hub) hu)
  · have h1 : sa ≠ 0 := hua.2.1
    have h2 : sb ≠ 0 := hub.2.1
    field_simp

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
