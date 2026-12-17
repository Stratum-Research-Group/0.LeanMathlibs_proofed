import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ImagePointNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LiftAlongResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

section
variable {K KH : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH]

theorem idealNorm_congr {k L : Type u} [CommRing k] [Field L] [Algebra k L] {V : PointSpace k L} {I J : IdealSheaf k L}
    (h : ∀ R ∈ V, I R = J R) (w : LocalSeminorm k L) : idealNorm V I w = idealNorm V J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, by rwa [h R hR], rfl⟩

theorem exists_isUnitIn_of_one_mem_spanIn {L : Type u} [Field L] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) L]
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) L} (hR : IsLocalSubalgebra R) {G : Set L} (hG : G ⊆ R) (h1 : (1 : L) ∈ spanIn R G) :
    ∃ g ∈ G, IsUnitIn R g := by
  by_contra hc
  push Not at hc
  have hsub : G ⊆ nonUnitsIn R := fun g hg => ⟨hG hg, hc g hg⟩
  have h2 : spanIn R G ⊆ spanIn R (nonUnitsIn R) := Submodule.span_mono hsub
  rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).nonU_add hR] at h2
  exact (h2 h1).2 ⟨R.one_mem, one_ne_zero, by simp⟩

theorem exists_liftAlongResidueMap_of_mem_tube {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W)
    {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH) (hρ : IsResidueMap O ρ)
    (FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0) (hH : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IsComponentFrame F W O ρ FH) (w' : LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH)
    (hw' : w' ∈ FH.tube FH.X) :
    ∃ (R0 : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hR0O : R0 ≤ O) (hloc : ∀ x : O, (x : K) ∈ R0 → ρ x ∈ w'.R ∧
      (IsUnitIn w'.R (ρ x) → IsUnitIn R0 (x : K))),
      R0 ∈ F.X ∧ (1 : K) ∈ F.π R0 ∧ (∃ Rx ∈ F.X, (liftAlongResidueMap ρ w' R0 hR0O hloc).IsCentredAt Rx) ∧
      (∀ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, A ≤ R0 → w'.R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint O ρ A)) →
        IsNormal (imagePoint O ρ R0) → w'.R = imagePoint O ρ R0) ∧
      (∃ A, A ≤ R0 ∧ w'.R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint O ρ A))) ∧
      ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X J →
        idealNorm F.X J (liftAlongResidueMap ρ w' R0 hR0O hloc) = idealNorm FH.X (pullbackAlong W O ρ (pullback F.X J)) w' := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.valuativePointProperties p
  obtain ⟨hWv, -, hMod, hπW, -, hoff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  obtain ⟨hw'X, hw'1, S, hSX, hSc⟩ := hw'
  have hw'X' := hw'X
  have hSX' := hSX
  rw [hH.1] at hw'X' hSX'
  obtain ⟨A₀, hA₀, hA₀W, hA₀O, hsp₀⟩ := hw'X'
  obtain ⟨A₁, hA₁, hA₁W, hA₁O, hsp₁⟩ := hSX'
  have hQl : IsLocalSubalgebra (preimageSubalgebra ρ w'.R) := isLocalRing_comap hρ.2 (hP.loc w')
  have himg₀ : imagePoint O ρ A₀ ≤ w'.R := (RadiusTorsor.le_normalization _).trans (RadiusTorsor.le_of_mem_spec hsp₀)
  have himg₁ : imagePoint O ρ A₁ ≤ S := (RadiusTorsor.le_normalization _).trans (RadiusTorsor.le_of_mem_spec hsp₁)
  obtain ⟨R0, ⟨hR0s, hdR0⟩, -⟩ := hb.centre hQl (le_comap_of_imagePoint_le hA₀O himg₀)
  have hR0W : R0 ∈ W := hA₀W hR0s
  have hR0O : R0 ≤ O := hdR0.1.trans comap_le
  have hloc : ∀ x : O, (x : K) ∈ R0 → ρ x ∈ w'.R ∧ (IsUnitIn w'.R (ρ x) → IsUnitIn R0 (x : K)) := by
    intro x hx
    refine ⟨(mem_comap.1 (hdR0.1 hx)).2, fun hU => ?_⟩
    by_contra hn
    exact (hdR0.2 ⟨hx, hn⟩).2 (isUnitIn_comap hρ.2 hU)
  refine ⟨R0, hR0O, hloc, ?_⟩
  have hQ₁l : IsLocalSubalgebra (preimageSubalgebra ρ S) := isLocalRing_comap hρ.2 (hP.cen_loc hSc)
  obtain ⟨RY, ⟨hRYs, hdRY⟩, -⟩ := hb.centre hQ₁l (le_comap_of_imagePoint_le hA₁O himg₁)
  have hQ₁Q : preimageSubalgebra ρ S ≤ preimageSubalgebra ρ w'.R := fun x hx => by
    obtain ⟨h, hm⟩ := mem_comap.1 hx; exact mem_comap.2 ⟨h, hSc.1 hm⟩
  obtain ⟨R0', ⟨hR0's, hdR0'⟩, -⟩ := hb.centre hQl ((le_comap_of_imagePoint_le hA₁O himg₁).trans hQ₁Q)
  have e0 : R0' = R0 := hv.dom_eq hWv (hA₁W hR0's) hR0W hQl hdR0' hdR0
  have hRYR0 : RY ≤ R0 := e0 ▸ le_center_of_dominates hRYs hR0's (hdRY.1.trans hQ₁Q) hdR0'
  have hcen : (liftAlongResidueMap ρ w' R0 hR0O hloc).IsCentredAt RY := liftAlongResidueMap_isCentredAt ρ hSc hRYR0 (fun y hy =>
    ⟨(mem_comap.1 (hdRY.1 hy)).2, fun hU => by
      by_contra hn; exact (hdRY.2 ⟨hy, hn⟩).2 (isUnitIn_comap hρ.2 hU)⟩)
  have hRYW : RY ∈ W := hA₁W hRYs
  obtain ⟨Rx, hRxX, hdRx⟩ := hMod.1 RY hRYW
  have hcenX : (liftAlongResidueMap ρ w' R0 hR0O hloc).IsCentredAt Rx := by
    refine ⟨hdRx.1.trans hcen.1, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hcen.2 f (hdRx.1 hf)
    refine ⟨h1, ?_⟩
    rw [h2]
    constructor
    · intro hn hU; exact hn ⟨hdRx.1 hU.1, hU.2.1, hdRx.1 hU.2.2⟩
    · intro hn hU; exact (hdRx.2 ⟨hf, hn⟩).2 hU
  have hR0off : (1 : K) ∈ pullback F.X F.π R0 := by
    obtain ⟨Tπ, -, hTπA, -, hTπ⟩ := hπW.1 A₀ hA₀ hA₀W
    have e := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ImagePoint.pullbackAlong_eq_spanIn_image hb hv hI hWv hπW.1 hρ.2 hA₀W hA₀O ⟨hTπA, hTπ⟩ (hP.loc w') himg₀
    have h1 : (1 : KH) ∈ pullbackAlong W O ρ (pullback F.X F.π) w'.R := by rw [← hH.2.1 _ hw'X]; exact hw'1
    rw [e] at h1
    obtain ⟨_, ⟨y, hyT, rfl⟩, hyU⟩ := exists_isUnitIn_of_one_mem_spanIn p (hP.loc w') (by
      rintro _ ⟨y, hyT, rfl⟩; exact himg₀ ⟨y, hTπA hyT, rfl⟩) h1
    have hyR0 : (y : K) ∈ R0 := RadiusTorsor.le_of_mem_spec hR0s (hTπA hyT)
    obtain ⟨-, hy0, hyi⟩ := (hloc y hyR0).2 hyU
    rw [hTπ R0 hR0s]
    have hm : (y : K) ∈ spanIn R0 Tπ := Submodule.subset_span hyT
    have := Submodule.smul_mem (Submodule.span R0 Tπ) (⟨(y : K)⁻¹, hyi⟩ : R0) hm
    have e1 : ((⟨(y : K)⁻¹, hyi⟩ : R0) • (y : K)) = 1 := by
      show (y : K)⁻¹ * y = 1; exact inv_mul_cancel₀ hy0
    rw [e1] at this; exact this
  obtain ⟨hR0X, hR01⟩ := (hoff R0).1 ⟨hR0W, hR0off⟩
  refine ⟨hR0X, hR01, ⟨Rx, hRxX, hcenX⟩, ?_, ⟨A₀, RadiusTorsor.le_of_mem_spec hR0s, hsp₀⟩, ?_⟩
  · intro A hAR0 hsp hN
    apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, b, hbN, hbU, rfl⟩ := ((hb.spec_iff.1 hsp).2.2 x hx)
      have hNB := RadiusTorsor.normalization_le_of_le (imagePoint_mono hAR0) hN
      obtain ⟨y, hyR0, rfl⟩ := hNB hbN
      obtain ⟨-, hy0, hyi⟩ := (hloc y hyR0).2 hbU
      have hyiO : (y : K)⁻¹ ∈ O := hR0O hyi
      have hmul : ρ y * ρ ⟨_, hyiO⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]; congr 1; apply Subtype.ext; simp [hy0]
      have hinv : (ρ y)⁻¹ ∈ imagePoint O ρ R0 := by
        rw [inv_eq_of_mul_eq_one_right hmul]; exact ⟨_, hyi, rfl⟩
      rw [div_eq_mul_inv]
      exact (imagePoint O ρ R0).mul_mem (hNB ha) hinv
    · rintro _ ⟨y, hy, rfl⟩; exact (hloc y hy).1
  · intro J hJ
    have hqJ := isAdmissibleIdeal_pullback_of_isBlowupModel p hW hJ
    rw [← hP.norm_pull F.var hWv hMod.1 hJ.1 ⟨RY, hRYW, hcen⟩]
    obtain ⟨T, hTfin, hTA, ⟨t0, ht0, -⟩, hT⟩ := hqJ.1 A₁ hA₁ hA₁W
    have hTRY : T ⊆ RY := fun t ht => RadiusTorsor.le_of_mem_spec hRYs (hTA ht)
    obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hWv hRYW hcen hTfin ⟨t0, ht0⟩ hTRY (hT RY hRYs)
    have e := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ImagePoint.pullbackAlong_eq_spanIn_image hb hv hI hWv hqJ.1 hρ.2 hA₁W hA₁O ⟨hTA, hT⟩ (hP.cen_loc hSc) himg₁
    have hT'fin : {z | ∃ y : O, (y : K) ∈ T ∧ z = ρ y}.Finite := by
      classical
      refine (hTfin.image (fun t => if h : t ∈ O then ρ ⟨t, h⟩ else 0)).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp [y.2]⟩
    have hT'ne : {z | ∃ y : O, (y : K) ∈ T ∧ z = ρ y}.Nonempty :=
      ⟨_, ⟨⟨t0, hA₁O (hTA ht0)⟩, ht0, rfl⟩⟩
    have hT'S : {z | ∃ y : O, (y : K) ∈ T ∧ z = ρ y} ⊆ S := by
      rintro _ ⟨y, hy, rfl⟩; exact himg₁ ⟨y, hTA hy, rfl⟩
    obtain ⟨⟨g', hg'T, hg'⟩, hle'⟩ := hP.norm FH.var hSX hSc hT'fin hT'ne hT'S e
    apply le_antisymm
    · rw [hg]
      have hgO : g ∈ O := hA₁O (hTA hgT)
      rw [show (liftAlongResidueMap ρ w' R0 hR0O hloc).v g = w'.v (ρ ⟨g, hgO⟩) from
        liftAlongResidueMap_toFun ρ ⟨g, hgO⟩ (hRYR0 (hTRY hgT))]
      exact hle' _ (by rw [e]; exact Submodule.subset_span ⟨⟨g, hgO⟩, hgT, rfl⟩)
    · rw [hg']
      obtain ⟨y, hyT, rfl⟩ := hg'T
      rw [← liftAlongResidueMap_toFun ρ (hloc := hloc) y (hRYR0 (hTRY hyT))]
      exact hle _ (by rw [hT RY hRYs]; exact Submodule.subset_span hyT)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback
