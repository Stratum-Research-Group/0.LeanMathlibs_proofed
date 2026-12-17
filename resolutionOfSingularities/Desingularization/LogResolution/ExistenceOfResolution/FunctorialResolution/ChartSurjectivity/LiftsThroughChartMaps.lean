import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.ExtensionAlongCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.CoordinateEmbeddings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointExistence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.LiftsThroughChartMaps
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' m : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C'} {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart m S''} {Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C''}
  {e : Fin n → Fin m}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.exists_lift_through_chart_map (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding C C' Φ C'' Ψ e)
    (je : S'' →+* WittVector p O)
    {τ' : Fin n' → O} (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' (je.comp Ψ.Φ) τ') (i'' : S →+* WittVector p O)
    {τ'' : Fin n → O}
    (hL'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C i'' τ'') (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp ((je.comp Ψ.Φ).comp Φ.Φ) i'')
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C ((je.comp Ψ.Φ).comp Φ.Φ) i'' < 1) :
    ∃ j'' : S' →+* WittVector p O, (∃ τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' j'' τ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (je.comp Ψ.Φ) j'' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C' (je.comp Ψ.Φ) j'' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C ((je.comp Ψ.Φ).comp Φ.Φ) i'' ∧
      Ideal.span {j'' (C'.equation p)} = Ideal.span {i'' (C.equation p)} ∧
      ∀ x, j'' (Φ.Φ x) - i'' x ∈ Ideal.span {i'' (C.equation p)} := by
  set j' := je.comp Ψ.Φ with hj'
  set i := j'.comp Φ.Φ with hi
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨J', hJ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n' S' C' j').1
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S C i).1
  obtain ⟨⟨τ, hLi, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp n S n' S' C C' Φ j' τ' J' J hL' hJ' hJ
  obtain ⟨ε, ψ, hψ, hspan, hagree⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne Vp n S hAC C i i'' τ τ'' J hLi hL'' hJ hsc hd
  have hξ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (i'' (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp n S C i'' τ'' hL''
  have hradε : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C i i'' := by
    have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius Vp n S C i τ J ε ψ hLi hJ hψ)
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp n S hAC C i i i'' (ψ.toRingHom.comp J) τ τ τ'' τ hLi hLi hL'' h1.1
      (fun s => by simp) (fun s => by
        have := hagree s
        rw [← neg_sub, Ideal.neg_mem_iff]; exact this) hsc hd
    rw [← h1.2, h2]
  obtain ⟨ψ'', hψ''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint Vp m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e ε 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.valuation_extendAlong_lt_one Vp e h.inj hψ.1)
  obtain ⟨J'', hJ''⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) m S'' C'' je).1
  have hLe : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C'' je (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.isLift_extendAlong Vp h je hLi
  obtain ⟨hLQ, hdQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius Vp m S'' C'' je (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) J'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e ε 0) ψ'' hLe hJ'' hψ''
  set Q := ψ''.toRingHom.comp J'' with hQ
  have hradQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e ε 0) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C i i'' := hradε ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.radius_extendAlong_le Vp e h.inj ε
  have hscQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp je Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.sameCentre_of_isBallPoint Vp C'' je J'' hJ'' ψ'' hψ''
  have hdQ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C'' je Q < 1 := by rw [hdQ]; exact lt_of_le_of_lt hradQ hd
  obtain ⟨hsc', hd'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistFunctoriality Vp n' S' m S'' hAC C' C'' Ψ je Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) hLe hLQ hscQ hdQ1
  obtain ⟨JQ, hJQ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) m S'' C'' Q).1
  obtain ⟨JQ', hJQ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n' S' C' (Q.comp Ψ.Φ)).1
  obtain ⟨⟨τQ, hLQ', -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp n' S' m S'' C' C'' Ψ Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) JQ JQ' hLQ hJQ hJQ'
  have hcong : ∀ s, (Q.comp Ψ.Φ).comp Φ.Φ s - (ψ.toRingHom.comp J) s ∈ Ideal.span {i'' (C.equation p)} := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.sub_mem_span_of_coords_sub_mem Vp hN hξ'' C _ _ (fun k => ?_) (fun s => ?_)
    · have e1 : (Q.comp Ψ.Φ).comp Φ.Φ (C.coord k) = Q (C''.coord (e k)) := by rw [h.coordinate_eq]; rfl
      have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C'' je J'' hJ'' ψ'' hψ'' (e k)
      have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C i J hJ ψ hψ k
      rw [e1, show Q (C''.coord (e k)) = ψ'' (J'' (C''.coord (e k))) from rfl, e2,
        show (ψ.toRingHom.comp J) (C.coord k) = ψ (J (C.coord k)) from rfl, e3, h.nu_eq, h.coordinate_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply e h.inj]
      simp [hi, hj']
    · have d1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hξ'' hψ'' (J'' (Ψ.Φ (Φ.Φ s)))
      have d2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hξ'' hψ (J s)
      rw [hJ''.1] at d1
      rw [hJ.1] at d2
      have heq : (Q.comp Ψ.Φ).comp Φ.Φ s - (ψ.toRingHom.comp J) s =
          (ψ'' (J'' (Ψ.Φ (Φ.Φ s))) - je (Ψ.Φ (Φ.Φ s))) - (ψ (J s) - i s) := by
        simp only [hQ, hi, hj', RingHom.comp_apply]
        rw [show ψ''.toRingHom (J'' (Ψ.Φ (Φ.Φ s))) = ψ'' (J'' (Ψ.Φ (Φ.Φ s))) from rfl,
          show ψ.toRingHom (J s) = ψ (J s) from rfl]; ring
      rw [heq]
      exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_sub_le_max hN hξ'' _ _)
        (max_lt (lt_of_le_of_lt d1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one Vp hψ''.1))
          (lt_of_le_of_lt d2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one Vp hψ.1)))
  have hcong' : ∀ x, (Q.comp Ψ.Φ) (Φ.Φ x) - i'' x ∈ Ideal.span {i'' (C.equation p)} := by
    intro x
    have e : (Q.comp Ψ.Φ) (Φ.Φ x) - i'' x =
        ((Q.comp Ψ.Φ).comp Φ.Φ x - (ψ.toRingHom.comp J) x) - (i'' x - ψ (J x)) := by
      simp only [RingHom.comp_apply]
      rw [show ψ.toRingHom (J x) = ψ (J x) from rfl]; ring
    rw [e]
    exact Ideal.sub_mem _ (hcong x) (hagree x)
  refine ⟨Q.comp Ψ.Φ, ⟨τQ, hLQ'⟩, hsc', le_trans hd' (hdQ ▸ hradQ), ?_, hcong'⟩
  have hmem : (Q.comp Ψ.Φ) (C'.equation p) ∈ Ideal.span {i'' (C.equation p)} := by
    have e : (Q.comp Ψ.Φ) (C'.equation p) = Q Ψ.v * (Q.comp Ψ.Φ) (Φ.Φ (C.equation p)) := by
      rw [RingHom.comp_apply, Ψ.map_relation, map_mul, h.definingElement_eq]; rfl
    rw [e]
    refine Ideal.mul_mem_left _ _ ?_
    have e2 : (Q.comp Ψ.Φ) (Φ.Φ (C.equation p)) =
        ((Q.comp Ψ.Φ) (Φ.Φ (C.equation p)) - i'' (C.equation p)) + i'' (C.equation p) := by ring
    rw [e2]
    exact Ideal.add_mem _ (hcong' _) (Ideal.mem_span_singleton_self _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.span_eq_of_isDistinguished Vp hξ'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp n' S' C' _ τQ hLQ') hmem

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.LiftsThroughChartMaps
