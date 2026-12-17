import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.ModelIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.UniformizerUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.ClosedSubschemeGoodness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresUnderLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.GermsToFunctionField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ValuationRingHoms
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [hoi : IsOpenImmersion χ.c]
  (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.germ_eq_chartSection (s : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s := rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart : Prop := ∀ s, ∃ h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen s ∈ P.R, P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen s) ≤ 1

variable {M χ hgen P}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : χ.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ :=
  P.η.toRingHom.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen).codRestrict P.R (fun s => (hI s).1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom_apply (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom hI s = P.η ⟨_, (hI s).1⟩ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom_mem_range (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom hI s ∈ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)).range := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldIsValued_of_untiltNormIsValuation Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.ξ P.dist
  have hv := (hI s).2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P (hI s).1] at hv
  obtain ⟨x, hx⟩ := (hC.2.2.2.2.2.2 _).1 (by exact_mod_cast hv)
  exact ⟨x, hx⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingEquivRange : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ ≃+* (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)).range :=
  RingEquiv.ofBijective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)).rangeRestrict
    ⟨fun a b h => IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : χ.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingEquivRange (P := P)).symm.toRingHom.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom hI).codRestrict _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom_mem_range hI))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.algebraMap_valuationRingHom (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI s) = P.η ⟨_, (hI s).1⟩ := by
  have := congrArg Subtype.val ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingEquivRange (P := P)).apply_symm_apply ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom hI s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fieldHom_mem_range hI s⟩)
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.germ_eq_zero_of_mem_span (a : χ.S) (ha : a ∈ Ideal.span {χ.C.equation p}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen a = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField
  simp only [RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
  simp

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI) (fun a ha => by
    apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.algebraMap_valuationRingHom, map_zero]
    have : (⟨_, (hI a).1⟩ : P.R) = 0 := Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.germ_eq_zero_of_mem_span a ha)
    rw [this, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom_mk (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom hI (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI s := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X :=
  Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom hI)) ≫ χ.c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI ⁻¹ᵁ (χ.c ''ᵁ ⊤) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.preimage_image_top_eq_top _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI ⁻¹ᵁ Uc = ⊤ := by
  refine eq_top_iff.2 fun x _ => hsub ?_
  have : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI ⁻¹ᵁ (χ.c ''ᵁ ⊤) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top]; trivial
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.sectionValue_integralPoint (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (t : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (χ.c ''ᵁ ⊤) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI)
      ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) t))) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI t) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.sectionValue_chart Vp (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.quotientValuationRingHom hI)) χ.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuation_germ_eq_norm (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (s : χ.S) :
    P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen s) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI s) : ℝ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P (hI s).1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.algebraMap_valuationRingHom hI s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.isUnit_iff_norm_eq_one (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) : IsUnit y ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ y = 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp P.ξ P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.norm_mk_eq_untiltNorm Vp P.ξ P.dist]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.norm_le_one (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ y ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.norm_mk_eq_untiltNorm Vp P.ξ P.dist, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp _ _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ValuationRingHoms
