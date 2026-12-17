import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.extendChartQuotient_mk {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S'']
    [Algebra.Etale χ.S S''] (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'' (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap χ.S S'' s) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isStrict_extendChart {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S'']
    [Algebra.Etale χ.S S''] (π : V.IdealSheafData) {ι : Type} (B : ι → Set V) (h : χ.IsStrict π B) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').IsStrict π B := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun n => ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c)) = _
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.extendChartQuotient_mk]
    simp only [map_prod, map_pow]
    rfl
  · obtain ⟨L, hL, hB⟩ := h2 n
    refine ⟨L, hL, ?_⟩
    show (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c).base ⁻¹' B n = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, hB, Set.preimage_iUnion₂]
    refine Set.iUnion₂_congr fun l _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.factor_through_openImmersion {R T L : Type u} [CommRing R] [CommRing T] [CommRing L] [IsLocalRing L] (φ : R →+* T)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (η : R →+* L)
    (h : (Spec.map (CommRingCat.ofHom η)).base (IsLocalRing.closedPoint L) ∈
      Set.range (Spec.map (CommRingCat.ofHom φ)).base) :
    ∃ η' : T →+* L, η'.comp φ = η := by
  have H : Set.range (Spec.map (CommRingCat.ofHom η)).base ⊆
      Set.range (Spec.map (CommRingCat.ofHom φ)).base := by
    rintro _ ⟨x, rfl⟩
    have hx : x ⤳ IsLocalRing.closedPoint L := IsLocalRing.specializes_closedPoint x
    exact (hx.map (Spec.map (CommRingCat.ofHom η)).base.hom.continuous).mem_open
      (Spec.map (CommRingCat.ofHom φ)).isOpenEmbedding.isOpen_range h
  let l := IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom η)) H
  refine ⟨(Spec.preimage l).hom, ?_⟩
  have e : Spec.map (CommRingCat.ofHom ((Spec.preimage l).hom.comp φ)) =
      Spec.map (CommRingCat.ofHom η) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage,
      IsOpenImmersion.lift_fac]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_wittVector (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsLocalRing (WittVector p O) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
  have e : (1 - x).coeff 0 = 1 - x.coeff 0 := by
    have := (WittVector.constantCoeff : WittVector p O →+* O).map_sub 1 x
    simpa [WittVector.constantCoeff_apply] using this
  rw [e]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.valuation_coeff_zero_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    Vp.v (ξ.coeff 0) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := h
  have e : (WittVector.teichmuller p a + (p : WittVector p O) * w).coeff 0 = a := by
    have := (WittVector.constantCoeff : WittVector p O →+* O).map_add
      (WittVector.teichmuller p a) ((p : WittVector p O) * w)
    rw [map_mul, map_natCast, CharP.cast_eq_zero O p, zero_mul, add_zero] at this
    simpa [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] using this
  rw [e]
  exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_quotient_distinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    IsLocalRing (WittVector p O ⧸ Ideal.span {ξ}) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_wittVector Vp
  haveI : Nontrivial (WittVector p O ⧸ Ideal.span {ξ}) := by
    refine Ideal.Quotient.nontrivial_iff.mpr ?_
    rw [Ne, Ideal.span_singleton_eq_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.valuation_coeff_zero_lt_one Vp h).ne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
