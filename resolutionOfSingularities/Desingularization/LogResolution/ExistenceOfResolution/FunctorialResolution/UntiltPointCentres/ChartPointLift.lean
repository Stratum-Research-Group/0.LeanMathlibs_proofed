import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartPointLift
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_support_iff_mem_asIdeal_of_span {R : Type u} [CommRing R] (J : (Spec (CommRingCat.of R)).IdealSheafData) (r : R)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec J = (Ideal.span {r} : Set R)) (w : Spec (CommRingCat.of R)) :
    w ∈ J.support ↔ r ∈ (w : PrimeSpectrum R).asIdeal := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf J
  have hI' : Ideal.span {r} = I := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
    rw [← hI, hJ] at h
    exact SetLike.coe_injective h
  rw [hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, ← hI', Ideal.map_span, Set.image_singleton,
    Scheme.zeroLocus_span, ← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_support_comap_chart_iff {Y : Scheme.{u}} (π : Y.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (w : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :
    w ∈ (π.comap χ.c).support ↔
      Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈ (w : PrimeSpectrum _).asIdeal :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_support_iff_mem_asIdeal_of_span _ _ hπ w

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chartPoint_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {Y : Scheme.{u}} (π : Y.IdealSheafData)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c]
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ Y)
    (hcl : ∃ y0, (∀ z, z ⤳ y0) ∧ g.base y0 ∈ Set.range χ.c.base ∧ g.base y0 ∈ π.support)
    (hgen : ∀ y : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})),
      (y : PrimeSpectrum _).asIdeal = ⊥ → g.base y ∉ π.support) :
    ∃ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ ∃ h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ},
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = g := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ξ hξ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  obtain ⟨y0, hsp, hyr, hyZ⟩ := hcl
  have hy0 : y0 = IsLocalRing.closedPoint _ :=
    ((hsp _).antisymm (IsLocalRing.specializes_closedPoint y0)).eq.symm
  have hrange : Set.range g.base ⊆ Set.range χ.c.base := by
    rintro _ ⟨z, rfl⟩
    exact ((hsp z).map g.continuous).mem_open χ.c.isOpenEmbedding.isOpen_range hyr
  set l := IsOpenImmersion.lift χ.c g hrange with hldef
  have hl : l ≫ χ.c = g := IsOpenImmersion.lift_fac _ _ _
  set η := Spec.preimage l with hηdef
  have hη : Spec.map η = l := Spec.map_preimage l
  set xa := Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) with hxa
  have hpt : ∀ y, l.base y ∈ (π.comap χ.c).support ↔ g.base y ∈ π.support := by
    intro y
    rw [Scheme.IdealSheafData.support_comap]
    show χ.c.base (l.base y) ∈ π.support ↔ _
    rw [← Scheme.Hom.comp_apply, hl]
  have hmem : ∀ y, g.base y ∈ π.support ↔ η.hom xa ∈ (y : PrimeSpectrum _).asIdeal := by
    intro y
    rw [← hpt, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.mem_support_comap_chart_iff π χ hπ, ← hη]
    rfl
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η.hom xa)
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a < 1 := by
    have h1 := (hmem y0).1 hyZ
    rw [hy0] at h1
    have hnu : ¬ IsUnit (η.hom xa) := by
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]; exact h1
    rw [← ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp ξ hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk] at hnu
    exact lt_of_le_of_ne (hN.2.2.2.2.2.1 a) hnu
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a := by
    have hb : (⊥ : Ideal (WittVector p O ⧸ Ideal.span {ξ})).IsPrime := Ideal.isPrime_bot
    have h1 : η.hom xa ∉ (⊥ : Ideal _) := fun h => hgen ⟨⊥, hb⟩ rfl ((hmem _).2 h)
    refine lt_of_le_of_ne (zero_le) (fun h0 => h1 ?_)
    have := (hN.2.2.2.2.1 a).1 h0.symm
    rw [Ideal.mem_bot, ← ha, Ideal.Quotient.eq_zero_iff_mem]; exact this
  obtain ⟨j, hj, hspan, hmod⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPointHasChartLift p Y χ O Vp hAC hSF ξ hξ η.hom
    ⟨a, ha, hpos, hlt⟩
  refine ⟨j, hj, hspan, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq χ j hspan]
  have hq : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hspan) = η := by
    ext s
    exact (hmod s)
  rw [hq, hη, hl]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartPointLift
