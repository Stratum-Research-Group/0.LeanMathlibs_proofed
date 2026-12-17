import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ClosedPointsOfUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.Assembly
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.Refinements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallsTubesAndWindowUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupsAndChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.EtaleLiftingStep
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.centre_mem_of_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {f : X'.V ⟶ X.V} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f)
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (Q : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ X'.V) (hQ : Q ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    Q.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hj.2) ∈ (X'.π.support : Set X'.V) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltPoint_closedPoint_mem_support Vp χ X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hχ) j hj
  have e : ∀ x, f.base (Q.base x) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x := fun x => by rw [← hQ]; rfl
  rw [hf.1.2.1, Scheme.IdealSheafData.support_comap]
  show f.base (Q.base _) ∈ (X.π.support : Set X.V)
  exact (e _).symm ▸ h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.base_eq_of_comp_eq {A B C : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C} (h : a ≫ b = c) (x : A) :
    b.base (a.base x) = c.base x := by
  rw [← h]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.spec_map_comp_ofHom {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom (g.comp f)) = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.etale_lifting_step (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {s : ℕ} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s}
    {f : X'.V ⟶ X.V} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f)
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (Q : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ X'.V) (hQ : Q ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    ∃ (χa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (La : Fin s → Finset (Fin χa.n)) (γa : Fin χa.n → ℕ)
      (φa : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χa.S ⧸ Ideal.span {χa.C.equation p}))
      (ηa : (χa.S ⧸ Ideal.span {χa.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})),
      χa.IsStrictWithColours X' La γa ∧ χa.c ≫ f = Spec.map (CommRingCat.ofHom φa) ≫ χ.c ∧
      Spec.map (CommRingCat.ofHom ηa) ≫ χa.c = Q ∧ ηa.comp φa = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  obtain ⟨m, hm⟩ : ∃ m : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})),
      m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hξ := ⟨_, rfl⟩
  have hz : Q.base m ∈ (X'.π.support : Set X'.V) := by subst hm; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.centre_mem_of_lift Vp hf hχ j hj Q hQ
  have hmI : ∀ x, x ∈ m.asIdeal ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) x < 1 := by subst hm; exact fun x => Iff.rfl
  obtain ⟨χ₀, L₀, γ₀, w₀, h₀, -, hw₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_strict_chart_at (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p) X' _ hz
  obtain ⟨η₀, hη₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_lift_to_etale_chart_of_closed_point p O Vp hAC hF1 (j (χ.C.equation p)) hξ X'.V _ χ₀.c χ₀.et Q
    m hmI ⟨w₀, hw₀⟩
  have hPQ : Spec.map (CommRingCat.ofHom η₀) ≫ χ₀.c ≫ f =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c := by
    rw [← Category.assoc, hη₀, hQ]; rfl
  have := χ.et
  obtain ⟨ψ, hψ1, hψ2⟩ : ∃ ψ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶
      pullback (χ₀.c ≫ f) χ.c, ψ ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom η₀) ∧
        ψ ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) :=
    ⟨pullback.lift _ _ hPQ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨S₀, _, _, _, hS₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_etale_lift_of_etale_nbhd χ₀.S (χ₀.C.equation p) _
    (pullback.fst (χ₀.c ≫ f) χ.c) inferInstance (ψ.base m)
  obtain ⟨h₁, hh₁, ⟨wa, hwa⟩, -⟩ :=
    hS₀ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₀ S₀).equation p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ S₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ₀ S₀) (Ideal.quotientMap_comp_mk _)
  have e1 : h₁ ≫ (pullback.fst (χ₀.c ≫ f) χ.c ≫ χ₀.c) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₀ S₀).c := by
    rw [← Category.assoc, hh₁]; rfl
  have e2 : ψ ≫ (pullback.fst (χ₀.c ≫ f) χ.c ≫ χ₀.c) = Q := by
    rw [← Category.assoc, hψ1, hη₀]
  have k1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.base_eq_of_comp_eq e1 wa
  rw [hwa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.base_eq_of_comp_eq e2] at k1
  obtain ⟨h, w₂, hw₂, hoi₂, hd1, hd2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_localization_domain_chart p s X' χ₀ L₀ γ₀ h₀ S₀ wa (k1 ▸ hz)
  have hspec : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ₀ S₀ (Localization.Away h))) ≫
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ S₀)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ₀ S₀ (Localization.Away h), CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨ka, hka⟩ : ∃ ka, ka = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ₀ S₀ (Localization.Away h))) ≫ h₁ := ⟨_, rfl⟩
  have := χ₀.et
  have hka_fst : ka ≫ pullback.fst (χ₀.c ≫ f) χ.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h))) := by
    rw [hspec, hka, Category.assoc, hh₁]
  have het : Etale ka := by
    have h1 : Etale (ka ≫ (pullback.fst (χ₀.c ≫ f) χ.c ≫ χ₀.c)) := by
      rw [← Category.assoc, hka_fst]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₀ (Localization.Away h)).et
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ _ inferInstance h1
  have hka_pt : ka.base w₂ = ψ.base m := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.base_eq_of_comp_eq hka.symm w₂, hw₂, hwa]
  obtain ⟨ηa, hηa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_lift_to_etale_chart_of_closed_point p O Vp hAC hF1 (j (χ.C.equation p)) hξ _ _ ka het ψ
    m hmI ⟨w₂, hka_pt⟩
  obtain ⟨φa, hφ⟩ : ∃ φa : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+*
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₀ (Localization.Away h)).S ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₀ (Localization.Away h)).C.equation p}),
      Spec.map (CommRingCat.ofHom φa) = ka ≫ pullback.snd (χ₀.c ≫ f) χ.c :=
    ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ₀ S₀ (Localization.Away h)).comp (Spec.preimage (h₁ ≫ pullback.snd (χ₀.c ≫ f) χ.c)).hom,
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.spec_map_comp_ofHom _ _).trans (by rw [CommRingCat.ofHom_hom, Spec.map_preimage, hka, Category.assoc]; rfl)⟩
  obtain ⟨g, hg⟩ := h₀.2.2.1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₀ (Localization.Away h), L₀, γ₀, φa, ηa,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict X' χ₀ L₀ γ₀ h₀ (Localization.Away h) hd1 hd2
      ⟨(algebraMap χ₀.S (Localization.Away h)).comp g,
        RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hg⟩, ?_, ?_, ?_⟩
  · change (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h))) ≫ χ₀.c) ≫ f = _
    rw [← hka_fst, hφ]
    simp only [Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  · change Spec.map (CommRingCat.ofHom ηa) ≫ (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h))) ≫ χ₀.c) = Q
    rw [← e2, ← hηa, ← hka_fst]
    simp only [Category.assoc]
  · have e3 : Spec.map (CommRingCat.ofHom (ηa.comp φa)) = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.spec_map_comp_ofHom _ _).trans ?_
      erw [hφ]
      rw [← hψ2, ← hηa, Category.assoc]
    have e4 := congrArg CommRingCat.Hom.hom (Spec.map_injective e3)
    have e5 : ηa.comp φa = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j := by simpa using e4
    exact e5

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifting.EtaleLiftingStep
