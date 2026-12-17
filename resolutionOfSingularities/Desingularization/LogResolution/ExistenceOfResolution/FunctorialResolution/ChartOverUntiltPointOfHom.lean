import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartOverUntiltPointOfHom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.chart_over_untilt_point_of_chart_hom_point (p : ℕ) [Fact p.Prime] (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.ChartOverSamePoints.{u} p := by
  intro s X χ₁ L₁ γ₁ h₁ χ₂ L₂ γ₂ h₂ O _ _ _ Vp hAC hSF j₁ j₂ hc₁ hc₂ hsp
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
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isSeparated_affine_to_window X χ₁.c
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.quasiCompact_affine_to_window X χ₁.c
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isSeparated_affine_to_window X χ₂.c
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.quasiCompact_affine_to_window X χ₂.c
  let gP : pullback χ₁.c χ₂.c ⟶ X.V := pullback.snd _ _ ≫ χ₂.c
  obtain ⟨Y, e, hY⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale p s X (pullback χ₁.c χ₂.c) gP inferInstance inferInstance inferInstance
  obtain ⟨Y₁, e₁, hY₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale p s X χ₁.Domain χ₁.c χ₁.et inferInstance inferInstance
  obtain ⟨Y₂, e₂, hY₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale p s X χ₂.Domain χ₂.c χ₂.et inferInstance inferInstance
  let ψ₁ : Y.V ⟶ Y₁.V := e.hom ≫ pullback.fst _ _ ≫ e₁.inv
  let ψ₂ : Y.V ⟶ Y₂.V := e.hom ≫ pullback.snd _ _ ≫ e₂.inv
  have hψ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y₁ Y ψ₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isWindowDataHom_of_comp_smooth hY hY₁ ψ₁
    (by simp only [ψ₁, gP, Category.assoc, Iso.inv_hom_id_assoc, pullback.condition]) inferInstance
  have hψ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y₂ Y ψ₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isWindowDataHom_of_comp_smooth hY hY₂ ψ₂
    (by simp only [ψ₂, gP, Category.assoc, Iso.inv_hom_id_assoc]) inferInstance
  let σ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y₁.V p := ⟨χ₁.n, χ₁.S, χ₁.C, e₁.inv, inferInstance⟩
  let σ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y₂.V p := ⟨χ₂.n, χ₂.S, χ₂.C, e₂.inv, inferInstance⟩
  have hσ₁ : σ₁.IsStrictWithColours Y₁ L₁ γ₁ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff hY₁ inferInstance σ₁ L₁ γ₁).1
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_congr_map X χ₁ (e₁.inv ≫ e₁.hom ≫ χ₁.c) (by simp) inferInstance L₁ γ₁).2 h₁)
  have hσ₂ : σ₂.IsStrictWithColours Y₂ L₂ γ₂ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff hY₂ inferInstance σ₂ L₂ γ₂).1
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_congr_map X χ₂ (e₂.inv ≫ e₂.hom ≫ χ₂.c) (by simp) inferInstance L₂ γ₂).2 h₂)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ξ hξ
  let m := IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {ξ})
  let ρ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ pullback χ₁.c χ₂.c :=
    pullback.lift ρ₁ ρ₂ hρ
  let z' : Y.V := (ρ ≫ e.inv).base m
  have hu : (ρ ≫ e.inv) ≫ e.hom ≫ gP = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ := by
    simp only [gP, ρ, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd_assoc]
    rfl
  have hz : z' ∈ (Y.π.support : Set Y.V) := by
    rw [hY.1.2.1, Scheme.IdealSheafData.support_comap]
    show ((ρ ≫ e.inv) ≫ e.hom ≫ gP).base m ∈ (X.π.support : Set X.V)
    rw [hu]
    have hst : χ₂.IsStrict X.π X.B :=
      ⟨h₂.2.2.2.2.1, fun n => ⟨L₂ n, (h₂.2.2.2.2.2.2.2 n).1, (h₂.2.2.2.2.2.2.2 n).2⟩⟩
    obtain ⟨x, -, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ₂ X.π X.B hst j₂ hc₂
    exact ((IsLocalRing.specializes_closedPoint x).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂).base.hom.continuous).mem_closed
      X.π.support.isClosed hx
  let w₁ : χ₁.Domain := ρ₁.base m
  let w₂ : χ₂.Domain := ρ₂.base m
  have hw₁ : σ₁.c.base w₁ = ψ₁.base z' := by
    have e' : ρ₁ ≫ e₁.inv = (ρ ≫ e.inv) ≫ ψ₁ := by
      simp only [ψ₁, ρ, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst_assoc]
    exact congrArg (fun f => f.base m) e'
  have hw₂ : σ₂.c.base w₂ = ψ₂.base z' := by
    have e' : ρ₂ ≫ e₂.inv = (ρ ≫ e.inv) ≫ ψ₂ := by
      simp only [ψ₂, ρ, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd_assoc]
    exact congrArg (fun f => f.base m) e'
  obtain ⟨χ', L', γ', w', hs', hw', -, hO₁, hO₂⟩ :=
    hCM s Y₁ Y₂ Y ψ₁ ψ₂ hψ₁ hψ₂ σ₁ L₁ γ₁ hσ₁ σ₂ L₂ γ₂ hσ₂ z' hz w₁ w₂ hw₁ hw₂
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hSF ξ hξ Y.V (χ'.S ⧸ Ideal.span {χ'.C.equation p}) χ'.c χ'.et
    (ρ ≫ e.inv) m (fun x => by
      show x ∈ IsLocalRing.maximalIdeal _ ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp ξ hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm]
      exact ⟨fun h0 => lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp ξ x) h0, ne_of_lt⟩) ⟨w', hw'⟩
  have hgE : Etale (e.hom ≫ gP) := inferInstance
  let χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ' (e.hom ≫ gP) hgE
  have hs'' : χ''.IsStrictWithColours X L' γ' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff hY hgE χ' L' γ').2 hs'
  have hP : Spec.map (CommRingCat.ofHom η') ≫ χ''.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c := by
    change Spec.map (CommRingCat.ofHom η') ≫ χ'.c ≫ e.hom ≫ gP = _
    rw [reassoc_of% hη']
    exact hu
  obtain ⟨j', hj', hj'ξ, hj'η⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.chart_untilt_point_move_etale Vp hAC hSF X.π χ₂ h₂.2.2.2.2.1 j₂ hc₂ χ'' hs''.2.2.2.2.1 η' hP
  have hring : ∀ {R : Type u} [CommRing R] (φq : R →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
      (q : R →+* (WittVector p O ⧸ Ideal.span {ξ})) (pr : pullback χ₁.c χ₂.c ⟶ Spec (CommRingCat.of R)),
      Spec.map (CommRingCat.ofHom φq) = χ'.c ≫ e.hom ≫ pr → ρ ≫ pr = Spec.map (CommRingCat.ofHom q) →
      η'.comp φq = q := by
    intro R _ φq q pr h1 h2
    have h3 : Spec.map (CommRingCat.ofHom (η'.comp φq)) = Spec.map (CommRingCat.ofHom q) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, h1, reassoc_of% hη', Iso.inv_hom_id_assoc, h2]
    have h4 := Spec.map_injective h3
    exact congrArg CommRingCat.Hom.hom h4
  have hover₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.IsLogLiftOver X χ₁ L₁ χ'' L' j₁ j' := by
    obtain ⟨Φ, φq, φb, hq, hb, hc, -, hsm, hcol⟩ := hO₁
    have h1 : Spec.map (CommRingCat.ofHom φq) = χ'.c ≫ e.hom ≫ pullback.fst _ _ := by
      have := congrArg (· ≫ e₁.hom) hc
      simp only [ψ₁, σ₁, Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
      exact this.symm
    have hr := hring φq q₁ (pullback.fst _ _) h1 (pullback.lift_fst _ _ _)
    refine ⟨Φ, φq, φb, hq, hb, ?_, hsm, hcol, ?_⟩
    · rw [Category.comp_id]
      refine Eq.trans ?_ (congrArg (· ≫ χ₁.c) h1).symm
      change χ'.c ≫ e.hom ≫ pullback.snd _ _ ≫ χ₂.c = (χ'.c ≫ e.hom ≫ pullback.fst _ _) ≫ χ₁.c
      simp only [Category.assoc, pullback.condition]
    · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.same_untilt_point_of_log_chart_hom χ₁.C χ''.C Φ j₁ j' ξ h hj'ξ fun t => ?_
      have e1 : φq (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ (Φ.Φ t) := DFunLike.congr_fun hq t
      have e2 := DFunLike.congr_fun hr (Ideal.Quotient.mk _ t)
      exact (hj'η (Φ.Φ t)).trans
        ((congrArg η' e1).symm.trans (e2.trans (Ideal.quotEquivOfEq_mk h (j₁ t))))
  have hover₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.IsLogLiftOver X χ₂ L₂ χ'' L' j₂ j' := by
    obtain ⟨Φ, φq, φb, hq, hb, hc, -, hsm, hcol⟩ := hO₂
    have h1 : Spec.map (CommRingCat.ofHom φq) = χ'.c ≫ e.hom ≫ pullback.snd _ _ := by
      have := congrArg (· ≫ e₂.hom) hc
      simp only [ψ₂, σ₂, Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
      exact this.symm
    have hr := hring φq q₂ (pullback.snd _ _) h1 (pullback.lift_snd _ _ _)
    refine ⟨Φ, φq, φb, hq, hb, ?_, hsm, hcol, ?_⟩
    · rw [Category.comp_id]
      refine Eq.trans ?_ (congrArg (· ≫ χ₂.c) h1).symm
      change χ'.c ≫ e.hom ≫ pullback.snd _ _ ≫ χ₂.c = (χ'.c ≫ e.hom ≫ pullback.snd _ _) ≫ χ₂.c
      simp only [Category.assoc]
    · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.same_untilt_point_of_log_chart_hom χ₂.C χ''.C Φ j₂ j' ξ rfl hj'ξ fun t => ?_
      have e1 : φq (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ (Φ.Φ t) := DFunLike.congr_fun hq t
      have e2 := DFunLike.congr_fun hr (Ideal.Quotient.mk _ t)
      exact (hj'η (Φ.Φ t)).trans ((congrArg η' e1).symm.trans e2)
  exact ⟨χ'', L', γ', j', hs'', hj', hover₁, hover₂⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartOverUntiltPointOfHom
