import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.AdicCompleteIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleRefinement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.LocalLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.BaseChangeCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.LocalRefinement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.local_refinement : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientRefinementLocal.{u} p := by
  intro V s π ι B hV O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hsame
  obtain ⟨S', _, _, _, φ, η, hφ, hst', hη, hη2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.etale_refinement V s π B hV O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hsame
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_quotient_distinguished Vp hc₁.2
  set w : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').Domain := (Spec.map (CommRingCat.ofHom η)).base (IsLocalRing.closedPoint _) with hwdef
  have hw : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').c.base w ∈ (π.support : Set V) := by
    have h1 : w ∈ (π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').c).support := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_support_spec_iff, hst'.1, SetLike.coe_subset_coe, Ideal.span_le,
        Set.singleton_subset_iff]
      have e1 : Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').equation p})
          (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').α i) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S' (Ideal.Quotient.mk _ (∏ i, χ₁.C.coord i ^ χ₁.C.α i)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, map_prod (algebraMap χ₁.S S')]; simp only [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord]; rfl
      have e2 := congrArg (fun f => f (Ideal.Quotient.mk _ (∏ i, χ₁.C.coord i ^ χ₁.C.α i))) hη
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk] at e2
      have key : η (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').equation p})
          (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').α i)) ∈ IsLocalRing.maximalIdeal _ := by
        rw [e1, e2, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.not_isUnit_mk Vp hc₁.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.valuation_coeff_zero_monomial_lt_one Vp χ₁ j₁ hc₁)
      exact key
    rw [Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨h₂, S'', i1, i2, i3, i4, Φ, hOI, hwr, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.exists_local_logLift hV χ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S') hs₂.1 hst'.1 φ hφ w hw
  let χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S') h₂
  let Qtot := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S') (Localization.Away h₂) (p := p))
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom Qtot)) := hOI
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.factor_through_openImmersion Qtot η hwr
  let f1 : χ₁.S →+* S' := algebraMap χ₁.S S'
  let f2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').S →+* Localization.Away h₂ := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').S (Localization.Away h₂)
  let f3 : χ'.S →+* S'' := algebraMap χ'.S S''
  letI alg : Algebra χ₁.S S'' := (f3.comp (f2.comp f1)).toAlgebra
  have hf1 : f1.FormallyEtale := RingHom.formallyEtale_algebraMap.2 inferInstance
  have hf2 : f2.FormallyEtale := RingHom.formallyEtale_algebraMap.2 (inferInstance : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').S (Localization.Away h₂))
  have hf3 : f3.FormallyEtale := RingHom.formallyEtale_algebraMap.2 i3
  haveI hFE : Algebra.FormallyEtale χ₁.S S'' :=
    RingHom.formallyEtale_algebraMap.1 (RingHom.FormallyEtale.comp (RingHom.FormallyEtale.comp hf1 hf2) hf3)
  have ef1 : f1.EssFiniteType := RingHom.essFiniteType_algebraMap.2 inferInstance
  have ef2 : f2.EssFiniteType := RingHom.essFiniteType_algebraMap.2 (inferInstance : Algebra.EssFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S').S (Localization.Away h₂))
  have ef3 : f3.EssFiniteType := RingHom.essFiniteType_algebraMap.2 i4
  haveI hEFT : Algebra.EssFiniteType χ₁.S S'' :=
    RingHom.essFiniteType_algebraMap.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ ef1 ef2) ef3)
  obtain ⟨J, hJ, hξJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.exists_adic_complete_ideal Vp hc₁.2
  have hQm : ∀ q : χ₁.S, Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' S'').equation p}) (algebraMap χ₁.S S'' q) =
      Qtot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S' (Ideal.Quotient.mk _ q)) := fun q => rfl
  have hlift : ∀ q : χ₁.S, (η'.comp (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' S'').equation p}))) (algebraMap χ₁.S S'' q) =
      Ideal.Quotient.mk _ (j₁ q) := by
    intro q
    have e2 := congrArg (fun f => f (Ideal.Quotient.mk _ q)) hη
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk] at e2
    rw [RingHom.comp_apply, hQm, ← e2, ← hη']
    rfl
  obtain ⟨j'', hj1, hj2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete J hJ _ hξJ j₁ (η'.comp (Ideal.Quotient.mk _)) hlift
  have hF : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' S'').equation p = algebraMap χ₁.S S'' (χ₁.C.equation p) := by
    have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S') (Localization.Away h₂)).equation p = f2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').equation p) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining _ _
    have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S').equation p = f1 (χ₁.C.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining _ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart_equation]
    exact congrArg f3 (e1.trans (congrArg f2 e2))
  obtain ⟨hsp, -⟩ := hsame
  refine ⟨S'', i1, alg, hFE, hEFT, Φ, j'', RingHom.ext hj1, ⟨?_, fun x => ?_⟩, Qtot.comp φ,
    Qtot.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'), hcomm, RingHom.ext fun q => rfl, ?_⟩
  · have hv : j'' (Φ.Φ (χ₂.C.equation p)) = j'' Φ.v * j₁ (χ₁.C.equation p) := by rw [Φ.map_relation, map_mul, hF, hj1]
    rw [RingHom.comp_apply, hv, Ideal.span_singleton_mul_left_unit (Φ.v_unit.map j''), hsp]
  · have e3 := congrArg (fun f => f x) hcomm
    simp only [RingHom.comp_apply] at e3
    have hx := hη2 x (j'' (Φ.Φ x)) (by
      rw [hj2, RingHom.comp_apply, ← e3, ← hη']
      rfl)
    rw [← hsp, RingHom.comp_apply, ← Ideal.neg_mem_iff, neg_sub]
    exact hx
  · have k1 := Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom Qtot)
    have k2 := Spec.map_comp (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S')) (CommRingCat.ofHom Qtot)
    change Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom Qtot) ≫ χ₂.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S') ≫ CommRingCat.ofHom Qtot) ≫ χ₁.c
    rw [k1, k2, Category.assoc, Category.assoc, ← hφ]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.LocalRefinement
