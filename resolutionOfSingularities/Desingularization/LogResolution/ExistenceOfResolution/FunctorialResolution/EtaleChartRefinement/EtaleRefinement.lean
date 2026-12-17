import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleNeighborhoodLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleRefinement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.etale_refinement : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.EtaleRefinement.{u} p := by
  intro V s π ι B hV O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hsame
  obtain ⟨hI, hSP⟩ := hsame
  haveI := χ₂.et
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_quotient_distinguished Vp hc₂.2
  set q₁ := Ideal.quotientMap (Ideal.span {j₁ (χ₁.C.equation p)}) j₁
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) with hq₁
  set q₂ := Ideal.quotientMap (Ideal.span {j₂ (χ₂.C.equation p)}) j₂
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) with hq₂
  set E := (Ideal.quotEquivOfEq hI).toRingHom with hE
  let ψ₁ := Spec.map (CommRingCat.ofHom E) ≫ Spec.map (CommRingCat.ofHom q₁)
  let ψ₂ := Spec.map (CommRingCat.ofHom q₂)
  have hψ : ψ₁ ≫ χ₁.c = ψ₂ ≫ χ₂.c := by rw [Category.assoc]; exact hSP
  let ψ := pullback.lift ψ₁ ψ₂ hψ
  obtain ⟨S'', _, _, _, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.exists_etale_lift_of_etale_neighborhood χ₁.S (χ₁.C.equation p) (pullback χ₁.c χ₂.c) (pullback.fst χ₁.c χ₂.c)
    (ψ.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j₂ (χ₂.C.equation p)})))
  obtain ⟨h, hh, ⟨x₀, hx₀⟩, hoi⟩ := H ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ₁ S'') (Ideal.quotientMap_comp_mk _)
  have hrange : Set.range ψ.base ⊆ Set.range h.base := by
    rintro _ ⟨y, rfl⟩
    have hy : y ⤳ IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j₂ (χ₂.C.equation p)}) :=
      IsLocalRing.specializes_closedPoint y
    exact (hy.map ψ.base.hom.continuous).mem_open h.isOpenEmbedding.isOpen_range ⟨x₀, hx₀⟩
  let l := IsOpenImmersion.lift h ψ hrange
  have hl : l ≫ h = ψ := IsOpenImmersion.lift_fac _ _ _
  let η₀ := (Spec.preimage l).hom
  have hl' : Spec.map (CommRingCat.ofHom η₀) = l := by
    simp only [η₀, CommRingCat.ofHom_hom, Spec.map_preimage]
  let φ := (Spec.preimage (h ≫ pullback.snd χ₁.c χ₂.c)).hom
  have hφ' : Spec.map (CommRingCat.ofHom φ) = h ≫ pullback.snd χ₁.c χ₂.c := by
    simp only [φ, CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨S'', inferInstance, inferInstance, inferInstance, φ, ((Ideal.quotEquivOfEq hI).symm.toRingHom).comp η₀, ?_,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isStrict_extendChart χ₁ S'' π B hs₁, ?_, ?_⟩
  · show Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'')) ≫ χ₁.c = _
    rw [hφ', ← hh, Category.assoc, Category.assoc, pullback.condition]
  · have k : Spec.map (CommRingCat.ofHom (η₀.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S''))) = Spec.map (CommRingCat.ofHom (E.comp q₁)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hl', CommRingCat.ofHom_comp, Spec.map_comp, ← hh, ← Category.assoc, hl,
        pullback.lift_fst]
    have k2 := congrArg CommRingCat.Hom.hom (Spec.map_injective k)
    refine RingHom.ext fun y => ?_
    have k3 := congrArg (fun f => f y) k2
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply] at k3
    simp only [RingHom.comp_apply, k3, hE]
    exact (Ideal.quotEquivOfEq hI).symm_apply_apply _
  · intro x a ha
    have k : Spec.map (CommRingCat.ofHom (η₀.comp φ)) = Spec.map (CommRingCat.ofHom q₂) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hl', hφ', ← Category.assoc, hl, pullback.lift_snd]
    have k2 := congrArg CommRingCat.Hom.hom (Spec.map_injective k)
    have k3 := congrArg (fun f => f (Ideal.Quotient.mk _ x)) k2
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply] at k3
    rw [RingHom.comp_apply, k3, hq₂, Ideal.quotientMap_mk] at ha
    have k4 : (Ideal.quotEquivOfEq hI).symm.toRingHom (Ideal.Quotient.mk _ (j₂ x)) = Ideal.Quotient.mk _ (j₂ x) := by
      simp [Ideal.quotEquivOfEq_symm]
    rw [k4] at ha
    exact Ideal.Quotient.eq.1 ha

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleRefinement
