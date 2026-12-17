import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.SmoothLinkComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.ChartsOverWindowData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.exists_chart_over_of_windowDataHom (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) {s : ℕ} (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f)
    (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ) (h₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    (χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L₂ : Fin s → Finset (Fin χ₂.n)) (γ₂ : Fin χ₂.n → ℕ) (h₂ : χ₂.IsStrictWithColours X' L₂ γ₂)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (j₂ : χ₂.S →+* WittVector p O) (hc₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hin : ∀ x, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ ≫ f).base x ∈ Set.range χ₁.c.base) :
    ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ) (j' : χ'.S →+* WittVector p O),
      χ'.IsStrictWithColours X' L' γ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.IsLogLiftOver X' χ₂ L₂ χ' L' j₂ j' ∧
      ∃ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₁.C χ'.C) (φq : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
        (φb : (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)})),
        φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
        φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
        χ'.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ₁.c ∧
        Smooth (Spec.map (CommRingCat.ofHom φb)) ∧
        (∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L₁ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ₁.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l) ∧
        ∃ e : Ideal.span {(j'.comp Φ.Φ) (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)},
          Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ (j'.comp Φ.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ ≫ f := by
  set ξ := j₂ (χ₂.C.equation p) with hξdef
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ := hc₂.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ξ hξ
  let m := IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {ξ})
  have hmax : ∀ x, x ∈ m.asIdeal ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x < 1 := fun x => by
    show x ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp ξ hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm]
    exact ⟨fun h0 => lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp ξ x) h0, ne_of_lt⟩
  obtain ⟨η₁, hη₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hSF ξ hξ X.V (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) χ₁.c χ₁.et
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ ≫ f) m hmax (hin m)
  let q₂ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂
  let ρ₁ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ χ₁.Domain := Spec.map (CommRingCat.ofHom η₁)
  let ρ₂ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ χ₂.Domain := Spec.map (CommRingCat.ofHom q₂)
  have hρ : ρ₁ ≫ χ₁.c = ρ₂ ≫ (χ₂.c ≫ f) := by
    rw [hη₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Category.assoc]
  have := χ₁.et
  have := χ₂.et
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isSeparated_affine_to_window X χ₁.c
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.quasiCompact_affine_to_window X χ₁.c
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isSeparated_affine_to_window X' χ₂.c
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.quasiCompact_affine_to_window X' χ₂.c
  have : Smooth f := hf.1.1
  let gP : pullback χ₁.c (χ₂.c ≫ f) ⟶ X'.V := pullback.snd _ _ ≫ χ₂.c
  obtain ⟨Y, e, hY⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale p s X' (pullback χ₁.c (χ₂.c ≫ f)) gP inferInstance inferInstance inferInstance
  obtain ⟨Y₁, e₁, hY₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale p s X χ₁.Domain χ₁.c χ₁.et inferInstance inferInstance
  obtain ⟨Y₂, e₂, hY₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale p s X' χ₂.Domain χ₂.c χ₂.et inferInstance inferInstance
  let ψ₁ : Y.V ⟶ Y₁.V := e.hom ≫ pullback.fst _ _ ≫ e₁.inv
  let ψ₂ : Y.V ⟶ Y₂.V := e.hom ≫ pullback.snd _ _ ≫ e₂.inv
  have hψ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y₁ Y ψ₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isWindowDataHom_of_comp_smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.isWindowDataHom_comp hf hY) hY₁ ψ₁
    (by simp only [ψ₁, gP, Category.assoc, Iso.inv_hom_id_assoc, pullback.condition]) inferInstance
  have hψ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y₂ Y ψ₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isWindowDataHom_of_comp_smooth hY hY₂ ψ₂
    (by simp only [ψ₂, gP, Category.assoc, Iso.inv_hom_id_assoc]) inferInstance
  let σ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y₁.V p := ⟨χ₁.n, χ₁.S, χ₁.C, e₁.inv, inferInstance⟩
  let σ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y₂.V p := ⟨χ₂.n, χ₂.S, χ₂.C, e₂.inv, inferInstance⟩
  have hσ₁ : σ₁.IsStrictWithColours Y₁ L₁ γ₁ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff hY₁ inferInstance σ₁ L₁ γ₁).1
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_congr_map X χ₁ (e₁.inv ≫ e₁.hom ≫ χ₁.c) (by simp) inferInstance L₁ γ₁).2 h₁)
  have hσ₂ : σ₂.IsStrictWithColours Y₂ L₂ γ₂ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff hY₂ inferInstance σ₂ L₂ γ₂).1
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_congr_map X' χ₂ (e₂.inv ≫ e₂.hom ≫ χ₂.c) (by simp) inferInstance L₂ γ₂).2 h₂)
  let ρ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ pullback χ₁.c (χ₂.c ≫ f) :=
    pullback.lift ρ₁ ρ₂ hρ
  let z' : Y.V := (ρ ≫ e.inv).base m
  have hu : (ρ ≫ e.inv) ≫ e.hom ≫ gP = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ := by
    simp only [gP, ρ, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd_assoc]
    rfl
  have hz : z' ∈ (Y.π.support : Set Y.V) := by
    rw [hY.1.2.1, Scheme.IdealSheafData.support_comap]
    show ((ρ ≫ e.inv) ≫ e.hom ≫ gP).base m ∈ (X'.π.support : Set X'.V)
    rw [hu]
    have hst : χ₂.IsStrict X'.π X'.B := ⟨h₂.2.2.2.2.1, fun n => ⟨L₂ n, (h₂.2.2.2.2.2.2.2 n).1, (h₂.2.2.2.2.2.2.2 n).2⟩⟩
    obtain ⟨x, -, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ₂ X'.π X'.B hst j₂ hc₂
    exact ((IsLocalRing.specializes_closedPoint x).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂).base.hom.continuous).mem_closed
      X'.π.support.isClosed hx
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
    (ρ ≫ e.inv) m hmax ⟨w', hw'⟩
  have hgE : Etale (e.hom ≫ gP) := inferInstance
  let χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ' (e.hom ≫ gP) hgE
  have hs'' : χ''.IsStrictWithColours X' L' γ' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff hY hgE χ' L' γ').2 hs'
  have hP : Spec.map (CommRingCat.ofHom η') ≫ χ''.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c := by
    change Spec.map (CommRingCat.ofHom η') ≫ χ'.c ≫ e.hom ≫ gP = _
    rw [reassoc_of% hη']
    exact hu
  obtain ⟨j', hj', hj'ξ, hj'η⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.chart_untilt_point_move_etale Vp hAC hSF X'.π χ₂ h₂.2.2.2.2.1 j₂ hc₂ χ'' hs''.2.2.2.2.1 η' hP
  have hring : ∀ {R : Type u} [CommRing R] (φq : R →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
      (q : R →+* (WittVector p O ⧸ Ideal.span {ξ})) (pr : pullback χ₁.c (χ₂.c ≫ f) ⟶ Spec (CommRingCat.of R)),
      Spec.map (CommRingCat.ofHom φq) = χ'.c ≫ e.hom ≫ pr → ρ ≫ pr = Spec.map (CommRingCat.ofHom q) →
      η'.comp φq = q := by
    intro R _ φq q pr h1 h2
    have h3 : Spec.map (CommRingCat.ofHom (η'.comp φq)) = Spec.map (CommRingCat.ofHom q) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, h1, reassoc_of% hη', Iso.inv_hom_id_assoc, h2]
    have h4 := Spec.map_injective h3
    exact congrArg CommRingCat.Hom.hom h4
  have hover₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.IsLogLiftOver X' χ₂ L₂ χ'' L' j₂ j' := by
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
  obtain ⟨Φ, φq, φb, hq, hb, hc, -, hsm, hcol⟩ := hO₁
  have h1 : Spec.map (CommRingCat.ofHom φq) = χ'.c ≫ e.hom ≫ pullback.fst _ _ := by
    have := congrArg (· ≫ e₁.hom) hc
    simp only [ψ₁, σ₁, Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
    exact this.symm
  have hr := hring φq η₁ (pullback.fst _ _) h1 (pullback.lift_fst _ _ _)
  have hcf : χ''.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ₁.c := by
    rw [h1]
    change (χ'.c ≫ e.hom ≫ pullback.snd _ _ ≫ χ₂.c) ≫ f = (χ'.c ≫ e.hom ≫ pullback.fst _ _) ≫ χ₁.c
    simp only [Category.assoc, pullback.condition]
  have hspan : Ideal.span {(j'.comp Φ.Φ) (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)} := by
    show Ideal.span {j' (Φ.Φ (χ₁.C.equation p))} = _
    rw [Φ.map_relation, show j' (Φ.v * χ'.C.equation p) = j' Φ.v * j' (χ'.C.equation p) from map_mul j' _ _]
    exact (Ideal.span_singleton_mul_left_unit (Φ.v_unit.map j') _).trans hj'ξ
  refine ⟨χ'', L', γ', j', hs'', hj', hover₂, Φ, φq, φb, hq, hb, hcf, hsm, hcol, hspan, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← hη₁, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  rw [← hr]
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun t => ?_)
  have e1 : φq (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ (Φ.Φ t) := DFunLike.congr_fun hq t
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, Ideal.quotEquivOfEq_mk, e1]
  exact hj'η (Φ.Φ t)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.ChartsOverWindowData
