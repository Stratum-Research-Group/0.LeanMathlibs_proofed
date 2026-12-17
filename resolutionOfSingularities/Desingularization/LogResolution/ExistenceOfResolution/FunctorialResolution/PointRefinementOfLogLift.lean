import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartOverUntiltPointOfHom
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.Refinements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointRefinementOfLogLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.pointRefinement_of_logLiftRefinement (p : ℕ) [Fact p.Prime] (hLog : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.LogLiftRefinement.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.PointRefinement.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ χ₂ hπ₁ hπ₂ j₁ j₂ hc₁ hc₂ hsp
  obtain ⟨h, hsame⟩ := hsp
  set ξ := j₂ (χ₂.C.equation p) with hξdef
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ := hc₂.2
  let q₁ : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}) :=
    (Ideal.quotEquivOfEq h).toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₁ j₁)
  let q₂ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂
  let ρ₁ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ χ₁.Domain := Spec.map (CommRingCat.ofHom q₁)
  let ρ₂ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ χ₂.Domain := Spec.map (CommRingCat.ofHom q₂)
  have hρ : ρ₁ ≫ χ₁.c = ρ₂ ≫ χ₂.c := by
    simp only [ρ₁, ρ₂, q₁, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact hsame
  have := χ₁.et
  have := χ₂.et
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ξ hξ
  let m := IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {ξ})
  let ρ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ pullback χ₁.c χ₂.c := pullback.lift ρ₁ ρ₂ hρ
  have hu : ρ ≫ pullback.snd _ _ ≫ χ₂.c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ := by
    simp only [ρ, pullback.lift_snd_assoc]
    rfl
  have hz2 : (ρ ≫ pullback.snd _ _ ≫ χ₂.c).base m ∈ (X.π.support : Set X.V) := by
    have hst : χ₂.IsStrict X.π (Empty.elim : Empty → Set X.V) := ⟨hπ₂, fun n => n.elim⟩
    obtain ⟨x, -, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ₂ X.π _ hst j₂ hc₂
    rw [hu]
    exact ((IsLocalRing.specializes_closedPoint x).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂).base.hom.continuous).mem_closed
      X.π.support.isClosed hx
  obtain ⟨S'', _, _, _, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.etale_neighborhood_lift χ₁.S (χ₁.C.equation p) (pullback χ₁.c χ₂.c) (pullback.fst χ₁.c χ₂.c)
    inferInstance (ρ.base m)
  obtain ⟨hh, hhf, ⟨w₀, hw₀⟩, -⟩ := hN ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'')
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ₁ S'') (RingHom.ext fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk χ₁ S'' x)
  have hπ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'') X.π := by
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'')) ≫ χ₁.c)) =
      (Ideal.span {(Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p})
        (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').coord i ^ χ₁.C.α i))} : Set (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p}))
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hπ₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial]
  let φ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p}) :=
    (Spec.preimage (hh ≫ pullback.snd χ₁.c χ₂.c)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = hh ≫ pullback.snd χ₁.c χ₂.c := by
    simp only [φ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hc₀ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'').c = Spec.map (CommRingCat.ofHom φ) ≫ χ₂.c := by
    rw [hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_map, ← hhf, Category.assoc, Category.assoc, pullback.condition]
  have hw₀z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'').c.base w₀ ∈ (X.π.support : Set X.V) := by
    have k1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'').c.base w₀ = χ₂.c.base ((Spec.map (CommRingCat.ofHom φ)).base w₀) :=
      congrArg (fun f => f.base w₀) hc₀
    have k2 : (Spec.map (CommRingCat.ofHom φ)).base w₀ = (pullback.snd χ₁.c χ₂.c).base (hh.base w₀) :=
      congrArg (fun f => f.base w₀) hφ
    rw [k1, k2, hw₀]
    exact hz2
  obtain ⟨χ'', hπ'', Ψ', e, v, φ₀, Φ, hcoord, hxs, hv, hΨFF, hq₀, hc'', hoi, ⟨w'', hw''⟩, hΦ⟩ :=
    hLog s X χ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'') hπ₂ hπ₀ φ hc₀ w₀ hw₀z
  let φ₀' : (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}) := φ₀
  have hoi' : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀')) := hoi
  have hw1 : (Spec.map (CommRingCat.ofHom φ₀')).base w'' = w₀ := hw''
  have hcg : χ''.c = Spec.map (CommRingCat.ofHom φ₀') ≫ hh ≫ pullback.snd χ₁.c χ₂.c ≫ χ₂.c := by
    have e1 : χ''.c = Spec.map (CommRingCat.ofHom φ₀') ≫ (Spec.map (CommRingCat.ofHom φ) ≫ χ₂.c) :=
      hc''.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom φ₀') ≫ f) hc₀)
    rw [e1, hφ, Category.assoc]
  have hhet : Etale (hh ≫ pullback.fst χ₁.c χ₂.c) := by
    rw [hhf]; exact HasRingHomProperty.Spec_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_etaleQuotientMap χ₁ S'')
  have : Etale hh := Etale.of_comp (f := hh) (pullback.fst χ₁.c χ₂.c)
  have : Etale (Spec.map (CommRingCat.ofHom φ₀')) := inferInstance
  have hg : Etale (Spec.map (CommRingCat.ofHom φ₀') ≫ hh) := inferInstance
  have hw2 : (Spec.map (CommRingCat.ofHom φ₀') ≫ hh).base w'' = ρ.base m := by
    have k : (Spec.map (CommRingCat.ofHom φ₀') ≫ hh).base w'' =
        hh.base ((Spec.map (CommRingCat.ofHom φ₀')).base w'') :=
      rfl
    rw [k, hw1, hw₀]
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hSF ξ hξ (pullback χ₁.c χ₂.c) (χ''.S ⧸ Ideal.span {χ''.C.equation p})
    (Spec.map (CommRingCat.ofHom φ₀') ≫ hh) hg ρ m (fun x => by
      show x ∈ IsLocalRing.maximalIdeal _ ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp ξ hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm]
      exact ⟨fun h0 => lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp ξ x) h0, ne_of_lt⟩) ⟨w'', hw2⟩
  have hP : Spec.map (CommRingCat.ofHom η') ≫ χ''.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c := by
    have e2 := congrArg (· ≫ pullback.snd χ₁.c χ₂.c ≫ χ₂.c) hη'
    simp only [Category.assoc] at e2
    rw [hcg, e2]
    simp only [ρ, pullback.lift_snd_assoc]
    rfl
  obtain ⟨j'', hj'', hj''ξ, hj''η⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.chart_untilt_point_move_etale Vp hAC hSF X.π χ₂ hπ₂ j₂ hc₂ χ'' hπ'' η' hP
  have hring : ∀ {R : Type u} [CommRing R] (φq : R →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
      (q : R →+* (WittVector p O ⧸ Ideal.span {ξ})) (pr : pullback χ₁.c χ₂.c ⟶ Spec (CommRingCat.of R)),
      Spec.map (CommRingCat.ofHom φq) = Spec.map (CommRingCat.ofHom φ₀') ≫ hh ≫ pr →
      ρ ≫ pr = Spec.map (CommRingCat.ofHom q) → η'.comp φq = q := by
    intro R _ φq q pr h1 h2
    have h3 : Spec.map (CommRingCat.ofHom (η'.comp φq)) = Spec.map (CommRingCat.ofHom q) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, h1, ← h2, ← hη']
      simp only [Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h3)
  have hr₁ : η'.comp (φ₀'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'')) = q₁ :=
    hring _ q₁ (pullback.fst _ _) (by rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hhf]) (pullback.lift_fst _ _ _)
  have hr₂ : η'.comp (φ₀'.comp φ) = q₂ :=
    hring _ q₂ (pullback.snd _ _) (by rw [CommRingCat.ofHom_comp, Spec.map_comp, hφ]) (pullback.lift_snd _ _ _)
  let Ψ0 : S'' →+* χ''.S := Ψ'
  have hΨFF' : (Ψ0.comp (algebraMap χ₁.S S'')) (χ₁.C.equation p) = v * χ''.C.equation p := by
    show Ψ' (algebraMap χ₁.S S'' (χ₁.C.equation p)) = _
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining]; exact hΨFF
  have hq₁ : (φ₀'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'')).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp (Ψ0.comp (algebraMap χ₁.S S'')) := by
    refine RingHom.ext fun x => ?_
    show φ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'' (Ideal.Quotient.mk _ x)) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk]
    exact RingHom.congr_fun hq₀ (algebraMap χ₁.S S'' x)
  have hsp1 : Ideal.span {(j''.comp (Ψ0.comp (algebraMap χ₁.S S''))) (χ₁.C.equation p)} = Ideal.span {ξ} := by
    rw [RingHom.comp_apply, hΨFF', map_mul, Ideal.span_singleton_mul_left_unit (hv.map j'')]
    exact hj''ξ
  have hsp2 : Ideal.span {(j''.comp Φ.Φ) (χ₂.C.equation p)} = Ideal.span {ξ} := by
    rw [RingHom.comp_apply, Φ.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (Φ.v_unit.map j'')]
    exact hj''ξ
  refine ⟨χ'', hπ'', Ψ0.comp (algebraMap χ₁.S S''), e, v, φ₀'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S''), Φ, φ₀'.comp φ, j'',
    fun i => hcoord i, fun i => hxs i, hv, hΨFF', hq₁, ?_, hΦ, ?_, hj'', ⟨h.trans hsp1.symm, fun t => ?_⟩,
    ⟨hsp2.symm, fun t => ?_⟩⟩
  · rw [hcg, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hhf, Category.assoc, pullback.condition]
  · rw [hcg, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ, Category.assoc]
  · rw [h, ← Ideal.Quotient.eq]
    have e1 := hj''η ((Ψ0.comp (algebraMap χ₁.S S'')) t)
    have e2 := RingHom.congr_fun hq₁ t
    have e3 := RingHom.congr_fun hr₁ (Ideal.Quotient.mk _ t)
    simp only [RingHom.comp_apply] at e1 e2 e3 ⊢
    rw [e1, ← e2, e3]
    show Ideal.Quotient.mk _ (j₁ t) = (Ideal.quotEquivOfEq h) (Ideal.Quotient.mk _ (j₁ t))
    rw [Ideal.quotEquivOfEq_mk]
  · rw [← Ideal.Quotient.eq]
    have e1 := hj''η (Φ.Φ t)
    have e2 := RingHom.congr_fun hΦ t
    have e3 := RingHom.congr_fun hr₂ (Ideal.Quotient.mk _ t)
    simp only [RingHom.comp_apply] at e1 e2 e3 ⊢
    rw [e1, ← e2]
    exact e3.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointRefinementOfLogLift
