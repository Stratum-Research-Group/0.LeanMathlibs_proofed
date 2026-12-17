import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProjectiveChartImagePoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem normalizedClosureIsQuasiProjective : NormalizedClosureIsQuasiProjective.{u} p := by
  intro K _ _ _ F hF W hW O hOW hODVR KH _ _ _ ρ hρ
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p
  have hWv : IsNormalVariety W := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var (K := K) hW).1
  have hker := hρ.2
  have hsurj := hρ.1
  have hWqp : IsQuasiProjective W := by
    obtain ⟨J, hJ, rfl⟩ := hW
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormalizedBlowupQuasiProjective.normalizedBlowupPreservesQuasiProjective_of_frobeniusLiftBase (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizationFinite p) p.hB)
      K F.X J F.var hJ.1 hF.2.1
  obtain ⟨N₁, s, hs, hWo⟩ := hWqp
  obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.1 (hWo.1 hOW)
  have h0 : ∀ i, s i / s a₀ ∈ O := fun i =>
    RadiusTorsor.le_of_mem_spec ha₀ (ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts.div_mem_projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a₀ i)
  have hUfin : {z : KH | z ≠ 0 ∧ ∃ i, z = ρ ⟨s i / s a₀, h0 i⟩}.Finite :=
    (Set.finite_range (fun i => ρ ⟨s i / s a₀, h0 i⟩)).subset
      (by rintro z ⟨-, i, rfl⟩; exact ⟨i, rfl⟩)
  have hne0 : ρ ⟨s a₀ / s a₀, h0 a₀⟩ ≠ 0 := map_div_ne_zero hs h0 h0
  obtain ⟨N₂, t, ht⟩ := QuasiProjectiveNormalizedBlowup.exists_fin_range_eq hUfin ⟨_, hne0, a₀, rfl⟩
  have ht0 : ∀ j, t j ≠ 0 := fun j => by
    have h : t j ∈ Set.range t := ⟨j, rfl⟩
    rw [ht] at h; exact h.1
  have hidx : ∀ a, ∀ h1 : (∀ i, s i / s a ∈ O), ∃ b, t b = ρ ⟨s a / s a₀, h0 a⟩ := fun a h1 => by
    have h : ρ ⟨s a / s a₀, h0 a⟩ ∈ Set.range t := by
      rw [ht]; exact ⟨map_div_ne_zero hs h0 h1, a, rfl⟩
    exact h
  have hPξ0 : projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a₀ ≤ O :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h0 i)
  obtain ⟨b₀, hb₀⟩ := hidx a₀ h0
  have hfr0 : IsFractionField (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) t b₀) := by
    rw [← imagePoint_projectiveChart hs h0 h0 t ht b₀ hb₀]
    exact Normalization.isFractionField_imagePoint hb hker hsurj hPξ0 ha₀
  have hfr : ∀ b, IsFractionField (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) t b) :=
    ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts.isFractionField_projectiveChart ht0 hfr0
  obtain ⟨N₃, u', hu0, hsub⟩ := QuasiProjectiveNormalizedBlowup.ProjectiveClosure.exists_spec_normalization_subset_projectiveClosure hb hnf t ht0 hfr
  have hfrK : ∀ a, IsFractionField (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a) := by
    obtain ⟨⟨cs, -, ⟨A, hA⟩, hch, hWeq⟩, -⟩ := id hWv
    have htop : (⊤ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) ∈ W := by
      rw [hWeq]; exact Set.mem_biUnion hA (hb.top (hch A hA).2.1)
    obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 (hWo.1 htop)
    have hfa : IsFractionField (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a') := fun x => by
      obtain ⟨p', hp', q, hq, hqU, rfl⟩ := ((hb.spec_iff).1 ha').2.2 x trivial
      exact ⟨p', hp', q, hq, hqU.2.1, rfl⟩
    exact ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts.isFractionField_projectiveChart hs hfa
  have hcharts : ∀ S ∈ normalizedClosure W O ρ, ∃ B, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B ∧ S ∈ spec B ∧
      spec B ⊆ normalizedClosure W O ρ := by
    rintro S ⟨A, hA, hAW, hAO, hSA⟩
    exact ⟨_, (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hWv hOW hA hAW hAO).1, hSA,
      fun S' hS' => ⟨A, hA, hAW, hAO, hS'⟩⟩
  refine ⟨N₃, u', hu0, fun S hS => ?_, hcharts⟩
  obtain ⟨A₀, hA₀, hA₀W, hA₀O, hS0⟩ := hS
  obtain ⟨R₁, hR₁s, hd₁⟩ := exists_mem_spec_dominates_preimageSubalgebra hb hker hA₀O hS0
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hWo.1 (hA₀W hR₁s))
  have hR₁O : R₁ ≤ O := hd₁.1.trans comap_le
  have hPa : projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a ≤ R₁ := RadiusTorsor.le_of_mem_spec ha
  have h1 : ∀ i, s i / s a ∈ O := fun i => hR₁O (hPa (ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts.div_mem_projectiveChart s a i))
  obtain ⟨b, hbt⟩ := hidx a h1
  have himg := imagePoint_projectiveChart hs h0 h1 t ht b hbt
  have hR₁n : IsNormal R₁ := (hb.pt ⟨A₀, hA₀, hR₁s⟩).2.1
  have hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a)) :=
    (hnf (QuasiProjectiveNormalizedBlowup.projectiveChart_fg s a) (hfrK a)).1
  have hPR₁ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a) ≤ R₁ :=
    RadiusTorsor.normalization_le_of_le hPa hR₁n
  have hR₁P : R₁ ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a)) :=
    hb.mid ha (RadiusTorsor.le_normalization _) hPR₁
  have hD₀ := (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hWv hOW hA₀ hA₀W hA₀O).1
  have hle : ∀ hPO : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a) ≤ O,
      projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) t b ≤
        imagePoint O ρ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a)) := fun hPO => by
    rw [← himg]; exact imagePoint_mono (RadiusTorsor.le_normalization _)
  have hDA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a) ≤ O →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint O ρ
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a)))) := fun hPO => by
    refine (hnf (imagePoint_fg hPO hP.1) ?_).1
    intro x
    obtain ⟨c, hc, d, hd, hd0, rfl⟩ := hfr b x
    exact ⟨c, hle hPO hc, d, hle hPO hd, hd0, rfl⟩
  obtain ⟨hPO, hSP⟩ := mem_spec_normalization_imagePoint_of_isNormalAffineChart hb hker hA₀ hD₀ hS0 hR₁s hd₁ hP hR₁P hDA
  have heq : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint O ρ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a))) =
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint O ρ (projectiveChart (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) s a)) :=
    RadiusTorsor.normalization_eq_of_le_of_le_normalization (imagePoint_mono (RadiusTorsor.le_normalization _))
      (imagePoint_normalization_le_normalization_imagePoint hb hker hODVR.1 hPO)
  rw [heq, himg] at hSP
  exact hsub b hSP

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
