import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ClosedPointsOfUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.EtaleLiftingStep
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CentersLogLiftsAndTiltPairs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupsAndChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.TiltValuationsAndWindowDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.LiftingAlongMorphisms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.chartPoint_lifts_along_morphism (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLift.{u} p := by
  intro s X X' f hf O _ _ _ Vp hAC hF1 χ L γ hχ j hj Q hQ
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  obtain ⟨χa, La, γa, φa, ηa, ha, hca, hηa, hηφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.etale_lifting_step Vp hAC hF1 hf hχ j hj Q hQ
  obtain ⟨m, hm⟩ : ∃ m : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})),
      m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hξ := ⟨_, rfl⟩
  have hz : Q.base m ∈ (X'.π.support : Set X'.V) := by
    subst hm
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.centre_mem_of_lift Vp hf hχ j hj Q hQ
  have hmI : ∀ x, x ∈ m.asIdeal ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) x < 1 := by
    subst hm
    exact fun x => Iff.rfl
  have k0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.base_eq_of_comp_eq hηa m
  obtain ⟨S'', _, _, _, w'', Φ, hw'', hoi, hcomp⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_logLift_near_point p s X X' f hf χ L γ hχ χa La γa ha φa hca _ (k0 ▸ hz)
  have hc'' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S'')) ≫ χa.c) ≫ f =
      Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S'').comp φa)) ≫ χ.c := by
    rw [Category.assoc, hca, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.spec_map_comp_ofHom, Category.assoc]
  have hz'' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S'')) ≫ χa.c).base w'' ∈
      (X'.π.support : Set X'.V) := by
    show χa.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S''))).base w'') ∈ _
    rw [hw'', k0]
    exact hz
  obtain ⟨h, w₂, hw₂, hoi₂, hd1, hd2, hsm⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.smooth_chart_map_of_logLift_extension p s X X' f hf χ L γ hχ χa La γa ha S'' Φ
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S'').comp φa) hcomp hc'' w'' hz''
  have hspec : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χa S'' (Localization.Away h))) ≫
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S'')) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χa S'' (Localization.Away h), CommRingCat.ofHom_comp, Spec.map_comp]
  have hw₂' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)))).base w₂ =
      (Spec.map (CommRingCat.ofHom ηa)).base m := by
    have k := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.base_eq_of_comp_eq hspec.symm w₂
    exact k.symm.trans
      ((congrArg (fun y => (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa S''))).base y) hw₂).trans hw'')
  obtain ⟨g, hg⟩ := ha.2.2.1
  have hstrict := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict X' χa La γa ha (Localization.Away h) hd1 hd2
    ⟨(algebraMap χa.S (Localization.Away h)).comp g,
      RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hg⟩
  let Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χa (Localization.Away h)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.logChartHomComp Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleTowerLogLift χa S'' (Localization.Away h))
  have hqT : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)).comp φa).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp Ψ.Φ := by
    refine RingHom.ext fun x => ?_
    have e := DFunLike.congr_fun hcomp x
    have e2 := DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χa S'' (Localization.Away h) (p := p))
      (φa (Ideal.Quotient.mk _ x))
    simp only [RingHom.comp_apply] at e e2 ⊢
    rw [← e2, e]
    rfl
  have key : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h))) ≫ χa.c) ≫ f =
      Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)).comp φa)) ≫ χ.c := by
    rw [Category.assoc, hca, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have het : Etale (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)))) := by
    have h1 : Etale (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h))) ≫ χa.c) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χa (Localization.Away h)).et
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ χa.c χa.et h1
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_lift_to_etale_chart_of_closed_point p O Vp hAC hF1 (j (χ.C.equation p)) hξ _ _ _ het
    (Spec.map (CommRingCat.ofHom ηa)) m hmI ⟨w₂, hw₂'⟩
  have e5 : η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)) = ηa := by
    have e4 := congrArg CommRingCat.Hom.hom (Spec.map_injective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.spec_map_comp_ofHom _ _).trans hη'))
    simpa using e4
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χa (Localization.Away h), La, γa, hstrict, Ψ,
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)).comp φa,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ, hqT, Ideal.quotientMap_comp_mk _, key, hsm,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.tilt_colours_preimage_of_logLift p s X X' f hf χ L γ hχ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χa (Localization.Away h))
      La γa hstrict Ψ _ hqT key,
    η', ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom η') ≫
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h))) ≫ χa.c) = Q
    rw [← Category.assoc, hη', hηa]
  · have e6 : η'.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χa (Localization.Away h)).comp φa) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j := by
      rw [← RingHom.comp_assoc, e5]
      exact hηφ
    exact e6

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.LiftingAlongMorphisms
