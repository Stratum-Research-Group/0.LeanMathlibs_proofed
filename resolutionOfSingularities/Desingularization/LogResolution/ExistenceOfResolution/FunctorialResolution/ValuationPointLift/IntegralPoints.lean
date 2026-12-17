import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionsOfSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionFractions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.CentrePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.ValuationRingHoms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IntegralPoints
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p} [hoi : IsOpenImmersion χ.c]
  {hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
variable [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.section_mem_valuationRing (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) (U : X.Opens) (hUc : U ≤ Uc)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI ⁻¹ᵁ U = ⊤) (hgU : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ U) (f : Γ(X, U)) :
    ∃ h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU f ∈ P.R, P.η ⟨_, h⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) U hU f := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  set x0 : (Uc : Scheme.{u}) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint hI, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI)⟩
  have hx0U : x0 ∈ Uc.ι ⁻¹ᵁ U := by
    have : IsLocalRing.closedPoint _ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI ⁻¹ᵁ U := by rw [hU]; trivial
    exact this
  have hxu : x0 ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.centrePoint_mem hI
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU f ∈ M.point x0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.chartOfOpen_le_point M _ x0 hx0U ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).2 ⟨(Uc.ι.app U).hom f, rfl⟩)
  have hspec := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.point_mem_spec_chartOfOpen M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart χ hsub) _ hxu
  obtain ⟨a, ha, b, hb, hbu, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hspec).2.2 _ hm
  obtain ⟨a', rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).1 ha
  obtain ⟨b', rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).1 hb
  obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq M χ hsub hgen a'
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq M χ hsub hgen b'
  rw [hs, ht] at he
  rw [ht] at hbu
  have htu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI t) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.isUnit_at_centrePoint_iff hsub hI t).1 hbu
  have ht0 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI t) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact htu.ne_zero
  have hη := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.algebraMap_valuationRingHom hI t
  have hPu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen t) := by
    by_contra hn
    exact ht0 (hη.trans ((P.ker ⟨_, (hI t).1⟩).2 hn))
  have hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU f * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s := by
    rw [he, div_mul_cancel₀ _ hPu.2.1]
  have hmR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU f ∈ P.R := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen t)⁻¹ := by
      rw [← hrel, mul_inv_cancel_right₀ hPu.2.1]
    rw [this]; exact P.R.mul_mem (hI s).1 hPu.2.2
  refine ⟨hmR, ?_⟩
  have h1 : P.η ⟨_, hmR⟩ * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI t) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRingHom hI s) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.algebraMap_valuationRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.algebraMap_valuationRingHom, ← map_mul]; congr 1; exact Subtype.ext hrel
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_cross_mul M Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) hUc hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_chart_image_eq_top hI) hgU hgen f 1 _ _
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_one, mul_one]) hrel
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_one, mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.sectionValue_integralPoint, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.sectionValue_integralPoint] at hc
  exact mul_right_cancel₀ ht0 (h1.trans hc.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fraction_mem_valuationRing (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) {m : Kf}
    (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.IsFractionOfSections M Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) m) : ∃ h : m ∈ P.R, P.η ⟨m, h⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction M Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) m := by
  obtain ⟨U, hUc, hU, hgU, a, b, hb, h⟩ := hm
  obtain ⟨ha, ea⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.section_mem_valuationRing hsub hI U hUc hU hgU a
  obtain ⟨hb', eb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.section_mem_valuationRing hsub hI U hUc hU hgU b
  have hbu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU b) := by
    by_contra hn
    exact hb (eb.symm.trans ((P.ker ⟨_, hb'⟩).2 hn))
  have hme : m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU a * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgU b)⁻¹ := by rw [← h, mul_inv_cancel_right₀ hbu.2.1]
  have hmR : m ∈ P.R := by rw [hme]; exact P.R.mul_mem ha hbu.2.2
  refine ⟨hmR, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFraction_eq_div M Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) hUc hU hgU a b hb h, ← ea, ← eb, eq_div_iff (eb ▸ hb), ← map_mul]
  congr 1; exact Subtype.ext h

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.realizedRing_eq {ξ : WittVector p O} [IsDomain (WittVector p O ⧸ Ideal.span {ξ})]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hg : g ⁻¹ᵁ Uc = ⊤) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.fractionSubalgebra M Vp g hg = M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) := by
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.realizedUntiltPoint M Vp g hd hg) g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isRealizedPoint_realizedUntiltPoint (M := M) (Vp := Vp) (g := g) hd hg
  have : IsDomain (WittVector p O ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.realizedUntiltPoint M Vp g hd hg).ξ}) :=
    ‹IsDomain (WittVector p O ⧸ Ideal.span {ξ})›
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationRing_eq_localRing_imageOfGenericPoint (P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.realizedUntiltPoint M Vp g hd hg) M g hg h

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p} [hoi : IsOpenImmersion χ.c]
  {hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
variable [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRing_eq_at_integralPoint {SB : Scheme.{u}} [IsIntegral SB] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel SB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (fB : (Uc : Scheme.{u}) ⟶ SB)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB M fB) (xP : SB) (hxP : P.R = MB.point xP) (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) :
    fB.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI)) = xP ∧ P.R = M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI)) := by
  have hQR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.realizedRing_eq M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI)
  have D1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates P.R (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI))) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [← hQR] at hz; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fraction_mem_valuationRing hsub hI hz).1
    · obtain ⟨hz1, hz2⟩ := hz
      rw [← hQR] at hz1 hz2
      have h0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.evalFractionAlgHom_eq_zero_iff (M := M) (Vp := Vp) (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI) ⟨z, hz1⟩).2 hz2
      obtain ⟨hzP, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.fraction_mem_valuationRing hsub hI hz1
      refine ⟨hzP, fun hu => ?_⟩
      have : P.η ⟨z, hzP⟩ = 0 := by rw [hη]; exact h0
      exact ((P.ker _).1 this) hu
  have D2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_of_compatible MB M fB hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI))
  have D3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates P.R (MB.point (fB.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI)))) :=
    ⟨le_trans D2.1 D1.1, fun z hz => D1.2 (D2.2 hz)⟩
  obtain ⟨Ov, hOv, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.exists_valuation_dominates_point MB xP
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates Ov P.R := by rw [hxP]; exact hd
  have heq : fB.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI)) = xP :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.eq_of_dominates_point_of_valuation MB _ _ Ov hOv ⟨le_trans D3.1 hd'.1, fun z hz => hd'.2 (D3.2 hz)⟩ hd
  refine ⟨heq, le_antisymm ?_ D1.1⟩
  rw [hxP, ← heq]; exact D2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint_realizes {SB : Scheme.{u}} [IsIntegral SB] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel SB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (fB : (Uc : Scheme.{u}) ⟶ SB)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB M fB) (xP : SB) (hxP : P.R = MB.point xP) (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IsIntegralOnChart M χ hgen P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) := by
  refine ⟨fun U hUc hU hgU f => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.section_mem_valuationRing hsub hI U hUc hU hgU f, fun m hm => ?_⟩
  have hm' : m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.fractionSubalgebra M Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.realizedRing_eq M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.integralPoint hI) P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.preimage_integralPoint_eq_top hsub hI), ← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.valuationRing_eq_at_integralPoint MB fB hC xP hxP hsub hI).2]; exact hm
  exact hm'

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointLift.IntegralPoints
