import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosurePow
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelTubeNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isOpenSubspace_union {V₁ V₂ W : PointSpace k K} (h1 : IsOpenSubspace V₁ W) (h2 : IsOpenSubspace V₂ W) : IsOpenSubspace (V₁ ∪ V₂) W := by
  refine ⟨Set.union_subset h1.1 h2.1, fun R hR => ?_⟩
  rcases hR with h | h
  · obtain ⟨A, hA, hRA, hAV⟩ := h1.2 R h
    exact ⟨A, hA, hRA, hAV.trans Set.subset_union_left⟩
  · obtain ⟨A, hA, hRA, hAV⟩ := h2.2 R h
    exact ⟨A, hA, hRA, hAV.trans Set.subset_union_right⟩

theorem isPrincipalAt_of_one_mem {R : Subalgebra k K} {J : IdealSheaf k K} (hsub : J R ⊆ R) (hsp : spanIn R (J R) = J R)
    (h1 : (1 : K) ∈ J R) : IsPrincipalAt J R := by
  refine ⟨1, ?_⟩
  ext x
  constructor
  · intro hx
    show x ∈ Submodule.span R {1}
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨x, hsub hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · intro hx
    rw [← hsp]
    have hx' : x ∈ Submodule.span R {(1 : K)} := hx
    exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span h1))) hx'

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem levelOpenPartIsOpen : LevelOpenPartIsOpen.{u} p := by
  intro K _ _ F _ a b ha hb W V hW hVW r n
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p
  have hpa := (hI.ops ha.1 ha.1).2.2.1 r
  have hpb := (hI.ops hb.1 hb.1).2.2.1 r
  have hpπ := (hI.ops F.idl F.idl).2.2.1 n
  have hm := (hI.ops hpb hpπ).1
  have hl := (hI.ops hpa hm).2.1
  have hOv : LiesOver V F.X := fun R hR => (hM.var hW).2.2.1.1 R (hVW.1 hR)
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVW.2⟩
  have hpI := (hI.pull_idl F.var hVV hOv hl).1
  have hpJ := (hI.pull_idl F.var hVV hOv hm).1
  have hle := (hI.le_open hVV hpI hpJ).1
  have e : levelOpen F V a b r n = {R ∈ V | pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R ⊆
      pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R} := by
    ext R
    constructor
    · rintro ⟨hR, he⟩; exact ⟨hR, he.le⟩
    · rintro ⟨hR, hs⟩
      exact ⟨hR, Set.Subset.antisymm hs (IdealNormLevelNeighborhood.pullback_mono (fun R' => IdealNormLevelNeighborhood.subset_idealAdd_right _ _ R') R)⟩
  rw [e]
  exact ⟨fun R hR => hVW.1 hR.1, hle.2⟩

section
variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem mem_and_one_mem_boundaryIdeal_of_mem_normalizedBlowup {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hVX : IsOpenSubspace V F.X) (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J) (hJc : IsCosupportedIn V J (pullback F.X F.π))
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hS : S ∈ normalizedBlowup V J) (h1 : (1 : K) ∈ pullback F.X F.π S) :
    S ∈ F.X ∧ (1 : K) ∈ F.π S := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨R₀, hR₀, -, -, -, A, -, hSA, hd⟩ := id hS
  have hloc : IsLocalSubalgebra S := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.isLocalSubalgebra_of_mem_spec hB hSA
  have hvar := hN.var hVv hJ
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  rw [hI.pull_at F.var (hVX.1 hR₀) hloc hd] at h1
  have hπ0 := hI.at_pt hXo F.idl (hVX.1 hR₀)
  have h1π : (1 : K) ∈ F.π R₀ := by
    by_contra hn
    have hsub : F.π R₀ ⊆ nonUnitsIn S := by
      intro f hf
      refine hd.2 ⟨hπ0.1 hf, fun hu => hn ?_⟩
      rw [← hπ0.2.1]
      have : (1 : K) = (⟨f⁻¹, hu.2.2⟩ : R₀) • f := by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hu.2.1).symm
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h1' : (1 : K) ∈ nonUnitsIn S := by
      rw [← hB.nonU_add hloc]
      exact (Submodule.span_mono hsub) h1
    exact h1'.2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, hVX.2⟩
  have hJ0 := hI.at_pt hVo hJ hR₀
  have h1J : (1 : K) ∈ J R₀ := by
    have hc := hJc R₀ hR₀
    rw [hI.pull_self F.var F.idl (hVX.1 hR₀)] at hc
    obtain ⟨_, n, hn⟩ := hc h1π
    rw [one_pow, hJ0.2.1] at hn; exact hn
  have hR₀n : R₀ ∈ normalizedBlowup V J := (hN.of_princ hVv hJ hR₀).2 (isPrincipalAt_of_one_mem hJ0.1 hJ0.2.1 h1J)
  have heq : S = R₀ := hV.dom_eq hvar.1 hS hR₀n hloc ⟨le_rfl, subset_rfl⟩ hd
  rw [heq]
  exact ⟨hVX.1 hR₀, h1π⟩

end

theorem unionOffBoundaryIsOpen : UnionOffBoundaryIsOpen.{u} p := by
  intro K _ _ F _ m D _ j0 hj0 V V₁ V₀ hVX hlog hV01 hV0n
  obtain ⟨J, hJi, -, hJc, rfl⟩ := hlog
  rcases V.eq_empty_or_nonempty with hE | hne
  · have h0 : {S | S ∈ normalizedBlowup V J ∧ (1 : K) ∈ pullback F.X F.π S} = ∅ := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨R, hR, -⟩, -⟩
      rw [hE] at hR; exact hR
    rw [h0, Set.union_empty]; exact ⟨hV0n, hV01⟩
  · have hVv : IsNormalVariety V := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.openSubsetIsVariety p K V F.X F.var hVX hne
    have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties p
    have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
    have hvar := hN.var hVv hJi
    have hN1o : IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup V J) :=
      ⟨subset_rfl, fun R hR => (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt hvar.1 hR⟩
    have hOv : LiesOver (normalizedBlowup V J) F.X := fun S hS => by
      obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hS; exact ⟨R, hVX.1 hR, hdom⟩
    have hpI := (hI.pull_idl F.var hN1o hOv F.idl).1
    have hU := (hI.unit_open hN1o hpI).1
    have hU1 : IsOpenSubspace (V₀ ∪ {S | S ∈ normalizedBlowup V J ∧ (1 : K) ∈ pullback F.X F.π S}) (normalizedBlowup V J) := isOpenSubspace_union hV01 hU
    refine ⟨⟨?_, hU1.2⟩, hU1⟩
    rintro S (hS | ⟨hS, h1⟩)
    · exact hV0n.1 hS
    · obtain ⟨hSX, -⟩ := mem_and_one_mem_boundaryIdeal_of_mem_normalizedBlowup p hVX hVv hJi hJc hS h1
      have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt F.var hR⟩
      have hj00 := hI.at_pt hXo hj0.1 hSX
      obtain ⟨_, n, hn⟩ := hj0.2.2 S hSX h1
      rw [one_pow, hj00.2.1] at hn
      exact (hN.of_princ F.var hj0.1 hSX).2 (isPrincipalAt_of_one_mem hj00.1 hj00.2.1 hn)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart
