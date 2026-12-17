import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_le_of_mem_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {a b : WittVector p O ⧸ Ideal.span {ξ}}
    (h : a ∈ Ideal.span {b}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ b := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mul_le Vp ξ c b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {a b : WittVector p O ⧸ Ideal.span {ξ}}
    (h : Ideal.span {a} = Ideal.span {b}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ b :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_le_of_mem_span Vp ξ (h ▸ Ideal.mem_span_singleton_self a))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_le_of_mem_span Vp ξ (h.symm ▸ Ideal.mem_span_singleton_self b))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span {V : Scheme.{u}} (π : V.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _)) :
    π.comap χ.c = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)}) := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (π.comap χ.c)
  have h' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
  rw [← hI, h] at h'
  rw [hI, SetLike.coe_injective h']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {V : Scheme.{u}} (π : V.IdealSheafData)
    {ι : Type} (B : ι → Set V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (hs : χ.IsStrict π B) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (x : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})))
    (hsp : ∀ y, y ⤳ x) (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ₀.c]
    (hx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x ∈ Set.range χ₀.c.base)
    (h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ₀.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} : Set _)) :
    ∃ j₀ : χ₀.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ j₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₀ χ j₀ j := by
  have hrange : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base ⊆ Set.range χ₀.c.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hsp y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base.hom.continuous).mem_open (IsOpenImmersion.isOpen_range χ₀.c) hx
  set l := IsOpenImmersion.lift χ₀.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) hrange with hl
  have hfac : l ≫ χ₀.c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := IsOpenImmersion.lift_fac _ _ _
  set η₀ := (Spec.preimage l).hom with hη₀
  have hP : Spec.map (CommRingCat.ofHom η₀) ≫ χ₀.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c := by
    rw [hη₀, CommRingCat.ofHom_hom, Spec.map_preimage, hfac]
    rfl
  obtain ⟨τ₀, hτ, hne, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hspan : Ideal.span {η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))} =
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    have hc := congrArg (fun g => π.comap g) hP
    simp only [Scheme.IdealSheafData.comap_comp] at hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span π χ₀ h₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span π χ hs.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton] at hc
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective hc
  have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))) = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i)))
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, hn]
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a := by
    rw [hna]
    exact pos_iff_ne_zero.2 fun h0 => hne (Vp.eq_zero _ h0)
  obtain ⟨j₀, hCh₀, hsp₀, hj₀⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p V χ₀ O Vp hAC hSF (j (χ.C.equation p)) hj.2 η₀ ⟨a, ha, hpos, hna ▸ hlt⟩
  refine ⟨j₀, hCh₀, hsp₀, ?_⟩
  have hring : (Ideal.quotEquivOfEq hsp₀).toRingHom.comp (Ideal.quotientMap (Ideal.span {j₀ (χ₀.C.equation p)}) j₀
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) = η₀ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk]
    exact hj₀ s
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
  exact hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_corresponding_tilt_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ∃ τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) := by
  obtain ⟨⟨τ₀, hL⟩, hd⟩ := hj
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC (j (χ.C.equation p)) hd
  choose σ hσ using fun i => hsh (j (χ.C.coord i))
  obtain ⟨τ, -, hC, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists Vp χ.n χ.S hAC χ.C j τ₀ σ hL hd hσ
  have hker : ∀ a ∈ Ideal.span {((p : ℕ) : χ.S)}, τ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero O p, mul_zero]
  refine ⟨Ideal.Quotient.lift _ τ hker, ?_⟩
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : χ.S)}) τ hker) = τ :=
    RingHom.ext fun s => Ideal.Quotient.lift_mk (Ideal.span {((p : ℕ) : χ.S)}) τ hker
  rw [this]
  exact hC

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_ideal_unique_of_valuative_criterion (p : ℕ) [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealUnique.{u} p := by
  intro s T _hT Θ X J K K' _hJ hA hK hK'
  refine hV X.V X.str X.π X.B X.crs K K' hK.1 hK'.1 hK.2.1 hK'.2.1 ?_
  intro O _ _ _ Vp hAC hSF χ j hs hj
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B hs j hj
  obtain ⟨χ₀, L₀, γ₀, hst₀, hoi, hz₀, tb, Jb, hTI, -⟩ := hA.2.2 _ hx
  obtain ⟨j₀, hCh₀, hSame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF X.π X.B χ hs j hj x hsp χ₀ hz₀ hst₀.2.2.2.2.1
  obtain ⟨τb, hCorr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_corresponding_tilt_point Vp hAC χ₀ j₀ hCh₀
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V K O Vp χ₀ χ j₀ j hCh₀ hj hSame, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V K' O Vp χ₀ χ j₀ j hCh₀ hj hSame,
    hK.2.2 O Vp hAC hSF χ₀ L₀ γ₀ hst₀ tb Jb hTI j₀ τb hCh₀ hCorr,
    hK'.2.2 O Vp hAC hSF χ₀ L₀ γ₀ hst₀ tb Jb hTI j₀ τb hCh₀ hCorr]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
