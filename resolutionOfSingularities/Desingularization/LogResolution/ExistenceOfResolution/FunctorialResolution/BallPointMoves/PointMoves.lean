import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.BallPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.PointsThroughSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.PointMoves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.ball_point_move (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointMoves.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hF j₁ τ₁ hl₁ hd₁ τB ρ₀ ιB h hlB _hvB hρ₀ hιFF hι0 hιt ε ψ hψ
  obtain ⟨hlη, hdη, hdV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.ball_point_lift_properties Vp D.baseChart.C (j₁.comp D.baseLift.L.Φ) τB hlB ρ₀ ιB hιt ε ψ hψ
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j₁.comp D.baseLift.L.Φ) (ψ.toRingHom.comp ιB) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.hasSameCenter_ball_point Vp _ ιB hι0 ψ hψ
  obtain ⟨f, hf, hc⟩ := D.exists_reduction_comm
  have h1 : Ideal.span {j₁ (D.chart.C.equation p)} = Ideal.span {(j₁.comp D.baseLift.L.Φ) (D.baseChart.C.equation p)} := by
    rw [RingHom.comp_apply, D.baseLift.L.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (D.baseLift.L.v_unit.map j₁)]
  have hj₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart j₁ := ⟨⟨τ₁, hl₁⟩, hd₁⟩
  have hjB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.baseChart (j₁.comp D.baseLift.L.Φ) :=
    ⟨⟨τB, hlB⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ D.baseChart.C _ τB hlB⟩
  have hηc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.baseChart (ψ.toRingHom.comp ιB) := ⟨⟨τB, hlη⟩, hdη⟩
  have himg₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ D.chart j₁ D.baseChart (j₁.comp D.baseLift.L.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction ρ D.chart D.baseChart D.baseLift.L.Φ f hf hc j₁ _ h1 (fun sB => by simp)
  have hdlt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C (j₁.comp D.baseLift.L.Φ) (ψ.toRingHom.comp ιB) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp D.chart j₁ X.π ^ Bs.N := by
    rw [hdV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp D.chart_isStrict j₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial (Vp := Vp) hd₁ D.chart.C hl₁]
    have hsup : Finset.univ.sup (fun i => Vp.v (ε (Fin.castAdd 0 i))) < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      exact fun i _ => hψ.1 _
    have hpos : 0 < Vp.v ρ₀ := by
      rw [hρ₀]; exact pow_pos (pos_iff_ne_zero.2 (fun h0 => hl₁.2.1 (Vp.eq_zero _ h0))) _
    have key : Vp.v ρ₀ * Finset.univ.sup (fun i => Vp.v (ε (Fin.castAdd 0 i))) <
        Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ^ Bs.N := by
      rw [← hρ₀]; exact mul_lt_of_lt_one_right hpos hsup
    exact_mod_cast key
  have := D.baseChart_isOpenImmersion
  obtain ⟨χ', L', γ', j', hχ', hj', himg'⟩ := hMC O Vp hAC hF
    D.chart D.colors D.exponents D.chart_isStrict j₁ hj₁ D.baseChart D.baseColors D.baseExponents _ _ D.baseChart_isStrict D.baseChart_isOpenImmersion hjB hηc himg₁ hsc hdlt
  have hom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ D.chart j₁ χ' j' :=
    ⟨D.baseChart, D.baseColors, D.baseExponents, _, _, D.baseChart_isStrict, D.baseChart_isOpenImmersion, hjB, hηc, himg₁, himg', hsc, hdlt⟩
  obtain ⟨w, ⟨P₁, hP₁, hP₁w⟩, ⟨P', hP', hP'w⟩, -⟩ :=
    hE O Vp hAC hF D.chart D.colors D.exponents D.chart_isStrict χ' L' γ' hχ' j₁ j' hj₁ hj' hom
  rw [Category.comp_id] at hP₁ hP'
  subst hP₁ hP'
  have hwr : w ∈ Set.range D.chart.c.base := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp (j₁ (D.chart.C.equation p)) hd₁
    rw [← hP₁w _ (IsLocalRing.isClosed_singleton_closedPoint _)]
    exact ⟨_, rfl⟩
  obtain ⟨hsp', he'⟩ := himg'
  set σ := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hsp').toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' with hσdef
  have hσ : σ ≫ ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint D.baseChart (ψ.toRingHom.comp ιB) := by rw [hσdef, Category.assoc]; exact he'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ((ψ.toRingHom.comp ιB) (D.baseChart.C.equation p)) hdη
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp (j' (χ'.C.equation p)) hj'.2
  have hzr : ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of
      (WittVector p O ⧸ Ideal.span {(ψ.toRingHom.comp ιB) (D.baseChart.C.equation p)})))) → σ.base x ∈ Set.range D.chart.c.base := by
    intro x hx
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
    have hx0 : x = IsLocalRing.closedPoint _ := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hm)
    have hcp : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hsp').toRingHom)).base x =
        IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) := by
      rw [hx0]
      have : IsLocalHom (Ideal.quotEquivOfEq hsp').toRingHom :=
        ⟨fun a ha => (isUnit_map_iff (Ideal.quotEquivOfEq hsp') a).1 ha⟩
      exact IsLocalRing.comap_closedPoint (Ideal.quotEquivOfEq hsp').toRingHom
    have e : σ.base x = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base ((Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hsp').toRingHom)).base x) :=
      rfl
    rw [e, hcp, hP'w _ (IsLocalRing.isClosed_singleton_closedPoint _)]
    exact hwr
  obtain ⟨jQ, hjQ, himgQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.exists_chart_point_through_section X Bs.X.π ρ hO.2.1 Bs.X.B Vp hAC hF D.baseChart _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL D.baseChart_isStrict) hηc σ hσ D.chart D.chart_isStrict hzr
  refine ⟨jQ, hjQ, ⟨D.baseChart, D.baseColors, D.baseExponents, _, _, D.baseChart_isStrict, D.baseChart_isOpenImmersion, hjB, hηc, himg₁, himgQ, hsc, hdlt⟩, ?_,
    fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.sub_mem_span_of_image_point ρ D.chart D.baseChart D.baseLift.L.Φ f hf hc jQ _ himgQ x⟩
  rw [← hιFF]
  exact himgQ.1.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.PointMoves
