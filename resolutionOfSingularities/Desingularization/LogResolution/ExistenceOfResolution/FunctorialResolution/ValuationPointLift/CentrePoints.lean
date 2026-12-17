import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.UniformizerUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.ClosedSubschemeGoodness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ValuationRingHoms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.CentrePoints
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p} [hoi : IsOpenImmersion χ.c]
  {hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.mem_support_iff_not_mem_basicOpen (π : X.IdealSheafData) (m : χ.S)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) m} : Set _))
    (z : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :
    χ.c.base z ∈ π.support ↔
      χ.c.base z ∉ X.basicOpen ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv
        (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) m))) := by
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.mem_support_comap_iff π χ.c z).symm.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.mem_support_iff_not_mem_basicOpen _ _ hπ z).trans ?_)
  have e := Scheme.image_basicOpen χ.c ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) m))
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · rw [← e]; exact ⟨z, h, rfl⟩
  · rw [← e] at h
    obtain ⟨z', hz', hzz⟩ := h
    rwa [χ.c.isOpenEmbedding.injective hzz] at hz'

variable [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : X := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI).base (IsLocalRing.closedPoint _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI ∈ χ.c ''ᵁ ⊤ := ⟨_, trivial, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem_basicOpen_iff (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI ∈ X.basicOpen ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv
      (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s))) ↔ IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI s) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.closedPoint_mem_basicOpen_iff _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI) _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_section_value_eq (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom hI)) χ.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI)]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.isUnit_at_centrePoint_iff (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI)⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s) ↔ IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI s) := by
  set f := (χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s))
  set xu : (Uc : Scheme.{u}) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI)⟩
  have hxu : xu ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M _ hgen ((Uc.ι.app (χ.c ''ᵁ ⊤)).hom f) := rfl
  rw [e1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ M _ xu hxu, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.isUnitIn_point_stalkToField_iff M, ← Scheme.mem_basicOpen _ _ _ hxu,
    ← Scheme.preimage_basicOpen]
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI ∈ X.basicOpen f ↔ _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem_basicOpen_iff hI s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.is_centre_of_centrePoint (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI)⟩) := by
  have hxu : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI)⟩ : (Uc : Scheme.{u})) ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI
  have hspec := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.point_mem_spec_chartOfOpen M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub) _ hxu
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_of_isLocalization P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hspec).2 ?_
  intro a ha
  obtain ⟨a', rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).1 ha
  obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq M χ hsub hgen a'
  rw [hs]
  refine ⟨(hI s).1, (hI s).2, ?_⟩
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuation_germ_eq_norm hI s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.germ_eq_chartSection] at h1
  rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.isUnit_at_centrePoint_iff hsub hI s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.isUnit_iff_norm_eq_one]
  exact_mod_cast Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.norm_lt_one_of_centrePoint_mem_support (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (π : X.IdealSheafData) (m : χ.S)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) m} : Set _))
    (hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI ∈ π.support) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m) < 1 :=
  lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.norm_le_one _) fun h =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.mem_support_iff_not_mem_basicOpen π m hπ _).1 hz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem_basicOpen_iff hI m).2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.isUnit_iff_norm_eq_one _).2 h))

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p} [hoi : IsOpenImmersion χ.c]
  {hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
variable [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ne_zero_of_not_mem_support (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (π : X.IdealSheafData) (m : χ.S)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) m} : Set _))
    (hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec (ξ := P.ξ)) ∉ π.support) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI m ≠ 0 := by
  set f := (χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) m))
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec (ξ := P.ξ)) ∈ X.basicOpen f := by
    by_contra h
    exact hz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.mem_support_iff_not_mem_basicOpen π m hπ _).2 h)
  have h2 := (Scheme.mem_basicOpen X f _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI))).1 h1
  have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_ne_zero_iff_isUnit_germ Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI) f).2 h2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.sectionValue_integralPoint] at h3
  intro h0
  rw [h0, map_zero] at h3
  exact h3 rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.CentrePoints
