import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.TiltPairEstimate
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.UntiltTubeModel
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.ValuationOfUnitNearOne
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.MoveLiftOfBaseMap
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.UntiltPointRestrictionToBase
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.UntiltMove
section

open NNReal

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.existsUntiltMoveAtLevelZero (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ExistsUntiltMoveAtLevelZero k := by
  intro M hM K K' _ _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hN hp hBase hAC hStd R D S₁ _ G₀ ξ hξ J β τ hβ hbv
    hFFn hτ P hP hLP ηQ hηB hηv
  have hk : ∃ M : Submonoid ℤ, IsLocalization M k := ⟨M, hM⟩
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hD := (hC ξ hξ).2.1
  set Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap hk ξ hξ hD ηQ with hQdef
  have hQv : ∀ h, Q.seminorm h = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (ηQ h) : ℝ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap_seminorm hk ξ hξ hD ηQ
  refine ⟨Q, rfl, hQv, ?_⟩
  have hM' := hStd.2.2.2
  obtain ⟨hmv, hLQl, -, hdV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isMoveLift_comp_baseMap Vp G₀ hN J β τ hbv hLP.2.1
  have hLB := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isPointLift_comp Vp D.baseLift.L hLP.2.1
  have hLPB := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.isChartLift_base D.chart D.baseChart D.baseLift.L.Φ D.chart_baseLift_eq hLP hLB
  have hLQB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift D.baseChart (IsScalarTower.toAlgHom k K K') Q (J.comp G₀.ψ) (fun i => ∏ l, τ l ^ D.baseLift.L.a i l) := by
    refine ⟨fun a ha => ⟨Algebra.mem_top, ?_⟩, hLQl, fun s => ⟨Algebra.mem_top, (hηB s).symm⟩⟩
    obtain ⟨sB, hsB⟩ := D.baseChart.surj ⟨a, ha⟩
    have e : (IsScalarTower.toAlgHom k K K') a = algebraMap K K' ((D.baseChart.σ sB : D.baseChart.A) : K) := by
      rw [hsB]; rfl
    rw [e, hQv, hηB sB]
    have := ((hC ξ hξ).2.2.2.2.2.2 (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (Ideal.Quotient.mk _ (J (G₀.ψ sB))))).2 ⟨_, rfl⟩
    exact_mod_cast this
  have hπ0 : 0 < Vp.v (∏ i, τ i ^ D.chart.C.α i) := pos_iff_ne_zero.2 fun h => hLP.2.1.2.1 (Vp.eq_zero _ h)
  have hπB := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_monomial_comp Vp D.baseLift.L hLP.2.1
  have hsupβ : Finset.univ.sup (fun i => Vp.v (β i)) < 1 :=
    (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hβ i
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp D.baseChart.C ((J.comp G₀.ι₁).comp D.baseLift.L.Φ) (J.comp G₀.ψ) < Vp.v (∏ i, τ i ^ D.chart.C.α i) ^ N := by
    rw [hdV, hπB]; exact mul_lt_of_lt_one_right (pow_pos hπ0 N) hsupβ
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_le_untiltIdealNorm hC X'.F hM' D.chart hLP
  have hrad : Vp.v (∏ i, τ i ^ D.chart.C.α i) ^ N ≤ Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) := by
    rw [Real.le_toNNReal_iff_coe_le (pow_nonneg ((NNReal.coe_nonneg _).trans hU) N), NNReal.coe_pow]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hU N
  have hball : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P Q
      (Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N)) true := by
    refine ⟨D.baseChart, _, _, _, _, hLPB, hLQB, hmv.1, ?_⟩
    rw [if_pos rfl]
    exact lt_of_lt_of_le hd hrad
  have htilt : ∀ a, ∃ (vb c : O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P (X'.v a) vb ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue Q (X'.v a) (vb * c) ∧
      Vp.v (c - 1) < 1 := by
    intro a
    have hfac : (J.comp G₀.ι₁) (D.baseLift.v a) = WittVector.teichmuller p (∏ i, τ i ^ D.baseLift.av a i) *
        J (G₀.ι₁ (D.baseLift.uv a)) := by
      simp only [RingHom.comp_apply, D.baseLift.hv a, map_mul, map_prod, map_pow, hτ]
    have hW : IsUnit (J (G₀.ι₁ (D.baseLift.uv a))) := (D.baseLift.uv_unit a).map (J.comp G₀.ι₁)
    have key : ∃ vb c : O, (J.comp G₀.ι₁) (D.baseLift.v a) - WittVector.teichmuller p vb ∈ Ideal.span {P.ξ} ∧
        (J.comp G₀.ι₁) (D.baseLift.v a) - WittVector.teichmuller p (vb * c) ∈ Ideal.span {ξ} ∧ Vp.v (c - 1) < 1 := by
      rw [hfac]
      by_cases hq : Vp.v (∏ i, τ i ^ D.baseLift.av a i) = 0
      · refine ⟨0, 1, ?_, ?_, ?_⟩
        · rw [Vp.eq_zero _ hq]; simp
        · rw [Vp.eq_zero _ hq]; simp
        · rw [sub_self, map_zero]; exact zero_lt_one
      · have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ (WittVector.teichmuller p (∏ i, τ i ^ D.baseLift.av a i) * J (G₀.ι₁ (D.baseLift.uv a)) -
            WittVector.teichmuller p (∏ i, τ i ^ D.baseLift.av a i) * J (G₀.ι₁ (D.baseLift.uv a))) ≤
            0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ (WittVector.teichmuller p (∏ i, τ i ^ D.baseLift.av a i) * J (G₀.ι₁ (D.baseLift.uv a))) := by
          rw [sub_self, zero_mul, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ P.dist).2.2.2.2.1 0).2 (zero_mem _)]
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.tilt_pair_estimate Vp hAC P.dist P.dist hξ hq hW hW zero_lt_one hs
    obtain ⟨vb, c, h1, h2, h3⟩ := key
    refine ⟨vb, c, ?_, ⟨Algebra.mem_top, ?_⟩, h3⟩
    · obtain ⟨h, he⟩ := hLP.2.2 (D.baseLift.v a)
      have ev : ((D.chart.σ (D.baseLift.v a) : D.chart.A) : K') = X'.v a := D.chart_eq_value a
      have hx : X'.v a ∈ P.R := by rw [← ev]; exact h
      refine ⟨hx, ?_⟩
      rw [show P.η ⟨X'.v a, hx⟩ = P.η ⟨_, h⟩ from congrArg P.η (Subtype.ext ev.symm), ← he]
      exact congrArg _ (Ideal.Quotient.eq.2 h1)
    · change ηQ (X'.v a) = _
      rw [hηv a]
      exact congrArg _ (Ideal.Quotient.eq.2 h2)
  have hPX := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.mem_untiltTube_model X'.F hM' hP
  have hLQb := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isChartLift_restrictUntiltPoint D.baseChart hLQB
  have hLPb := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isChartLift_restrictUntiltPoint D.baseChart hLPB
  have hQlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π Q < 1 := by
    refine lt_of_le_of_lt (Real.sSup_le ?_ (NNReal.coe_nonneg
      (Vp.v (∏ i, (fun i => ∏ l, τ l ^ D.baseLift.L.a i l) i ^ D.baseChart.C.α i)))) (by exact_mod_cast hLQl.2.2)
    rintro t ⟨R', hR', hcR', g, hg, rfl⟩
    rw [X'.piEq R' hR'] at hg
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_le_of_mem_spanIn hC Q hcR'.1 (fun f hf => (hcR'.2 f hf).1) (fun _ _ => Algebra.mem_top)
      (NNReal.coe_nonneg _) ?_ g hg
    rintro _ ⟨f, ⟨R₀, hR₀, hd, hf⟩, rfl⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.seminorm_le_of_mem_of_isChartLift hC F₀.var D.baseChart hLQb hR₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isCenterOf_of_dominates _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isCenter_restrictUntiltPoint_comapBase hcR') hd) hf
  have hτv : ∀ a, Q.seminorm (X'.v a) = P.seminorm (X'.v a) := by
    intro a
    obtain ⟨vb, c, h1, h2, h3⟩ := htilt a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.seminorm_eq_of_isTiltAt hC h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.seminorm_eq_of_isTiltAt hC h2, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.valuation_eq_one_of_sub_one Vp h3, mul_one]
  have hwP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P ∈ X'.F.tube X'.F.X := ⟨hPX.1, hPX.2.1, hPX.2.2.1⟩
  obtain ⟨-, wPb, hResP, -, hcondP⟩ := (X'.tube _).1 hwP
  have eP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π wPb = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (K := K) P)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.idealNorm_congr hResP.1 (fun f => (hResP.2 f).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm P f).symm)
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (K := K) Q)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π wPb := by
    rw [eP, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.idealNorm_toLocalSeminorm, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.idealNorm_toLocalSeminorm, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltIdealNorm_eq_of_isChartLift hC F₀.var D.baseChart hLQb, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltIdealNorm_eq_of_isChartLift hC F₀.var D.baseChart hLPb]
  have hwQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC Q ∈ X'.F.tube X'.F.X := by
    refine (X'.tube _).2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.top_mem_of_isNormalVariety X'.F.var, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (K := K) Q), ⟨rfl, fun f => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm Q f⟩,
      ?_, ?_⟩
    · obtain ⟨Rb, hRb, hcb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.exists_center_of_lift hC D.baseChart hLQb
      refine ⟨?_, ?_, Rb, D.baseChart.sub hRb, hcb⟩
      · show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (⊤ : Subalgebra k K') ∈ F₀.X
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.comapBase_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.top_mem_of_isNormalVariety F₀.var
      · show (1 : K) ∈ F₀.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (⊤ : Subalgebra k K'))
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.comapBase_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.one_mem_top_of_isCoherentIdeal F₀.var F₀.idl
    · rw [e1]
      have e2 : (fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC Q).v (X'.v i)) = fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).v (X'.v i) :=
        funext hτv
      rw [e2]; exact hcondP
  obtain ⟨-, -, R', hR', hcR'⟩ := hwQ
  refine ⟨hPX, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.top_mem_of_isNormalVariety X'.F.var, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.one_mem_top_of_isCoherentIdeal X'.F.var X'.F.idl, ⟨R', hR', hcR'⟩, hQlt⟩, hball, fun a => ?_⟩
  obtain ⟨vb, c, h1, h2, h3⟩ := htilt a
  exact ⟨vb, c, h1, h2, by rw [if_pos rfl]; exact h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.UntiltMove
