import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.ValuationOfTilt
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestrictionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinatesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpaceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.OpenMovesArePolydiscPoints
open scoped BigOperators
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.v_sub_one_lt_one_of_one_sub_teichmuller_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {u : O}
    (h : 1 - WittVector.teichmuller p u ∈ Ideal.span {ξ}) : V.v (u - 1) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h
  have e := congrArg (WittVector.constantCoeff (p := p) (R := O)) hy
  simp only [map_mul, map_add, map_sub, map_one, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero] at e
  have e2 : WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
    WittVector.teichmuller_coeff_zero p a
  have e3 : WittVector.constantCoeff (WittVector.teichmuller p u) = u :=
    WittVector.teichmuller_coeff_zero p u
  rw [e2, e3] at e
  rw [Valuation.map_sub_swap, ← e, map_mul]
  calc V.v (WittVector.constantCoeff y) * V.v a ≤ 1 * V.v a := by gcongr; exact V.le_one _
    _ < 1 := by rw [one_mul]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.v_sub_one_lt_one_of_teichmuller_sub_teichmuller_mul_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {a u : O} (ha : V.v a ≠ 0)
    (h : WittVector.teichmuller p a - WittVector.teichmuller p (a * u) ∈ Ideal.span {ξ}) : V.v (u - 1) < 1 := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.v_sub_one_lt_one_of_one_sub_teichmuller_mem V hξ
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [← hN.2.2.2.2.1] at h ⊢
  have e : WittVector.teichmuller p a - WittVector.teichmuller p (a * u) =
      WittVector.teichmuller p a * (1 - WittVector.teichmuller p u) := by
    rw [map_mul]; ring
  rw [e, hN.2.1, hN.1] at h
  exact (mul_eq_zero.mp h).resolve_left ha
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.teichmuller_sub_teichmuller_mem_span_of_isTiltOfValue (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {x : K'} {a b : O} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x a)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x b) : WittVector.teichmuller p a - WittVector.teichmuller p b ∈ Ideal.span {P.ξ} := by
  obtain ⟨h, ha⟩ := ha
  obtain ⟨h', hb⟩ := hb
  obtain ⟨-, hdom, -⟩ := hCy P.ξ P.dist
  have e : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p a)) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) := by
    rw [← ha, ← hb]
  exact Ideal.Quotient.eq.mp (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) e)
end

end

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.openMovesArePolydiscPoints_of_existsLiftOfMemBall {k : Type u} [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.ExistsLiftOfMemBall k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesArePolydiscPoints k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ N l X' hp hb P hP S Q hQ
  obtain ⟨M, hM⟩ := hloc
  have : IsNoetherianRing k := IsLocalization.isNoetherianRing M k inferInstance
  have hBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hBase)
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k
  have hN : 1 ≤ N := hb.1
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy S.lift (∏ i, S.c.C.coord i ^ S.c.C.α i)
    simp only [IsScalarTower.coe_toAlgHom'] at e
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.untiltIdealNorm_boundaryIdeal_eq_seminorm_of_isLiftOf hBase hPt hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP
      S.lift, e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi)]
  have hr : Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hr1 : Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) < 1 := by
    rw [hr, S.ρval]
    exact pow_lt_one₀ (by positivity) S.lift.2.1.2.2 (by omega)
  obtain ⟨-, -, hball, htilt⟩ := hQ
  have hsep : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := F₀.var.2
  obtain ⟨j', τ', hj', hsc, hd⟩ := hB K K' p O V hac hCy F₀.π F₀.X hsep _ S.c P Q S.j S.τ _ true S.lift
    hr1.le (fun _ => hr1) hball
  rw [if_pos rfl] at hd
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V S.c.C S.j j' < 1 := hd.trans hr1
  obtain ⟨ε, ψ, hε, hspan, hdiff⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V S.c.n S.c.S hac S.c.C S.j j' S.τ τ' S.J S.lift.2.1 hj'.2.1 S.powerSeriesExt_compatible hsc hd1
  obtain ⟨hlψ, hdψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ S.lift.2.1 S.powerSeriesExt_compatible hε
  have hind := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift V S.c.n S.c.S hac S.c.C S.j S.j j' (ψ.toRingHom.comp S.J) S.τ S.τ τ' S.τ
    S.lift.2.1 S.lift.2.1 hj'.2.1 hlψ (fun s => by simp) (fun s => by
      have h := neg_mem (hdiff s)
      rw [neg_sub] at h
      exact h) hsc hd1
  have hjQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hj'
  have hγ : ∀ i, ∃ g : Oˣ, V.v ((g : O) - 1) < 1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue Q (X'.v i) (S.vb i * (g : O)) := by
    intro i
    obtain ⟨vb', c, h1P, h1Q, hc1⟩ := htilt i
    rw [if_pos rfl] at hc1
    obtain ⟨u, hu, hu1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.exists_eq_mul_of_valuation_eq V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.valuation_eq_of_isTiltAt k K' p O V hCy P (X'.v i) _ _ (S.tilt i) h1P)
    have hvb : V.v (S.vb i) ≠ 0 := by
      have h0 := S.vne i
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.seminorm_eq_of_isTiltOfValue hCy (S.tilt i)] at h0
      exact_mod_cast h0
    have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.teichmuller_sub_teichmuller_mem_span_of_isTiltOfValue hCy (S.tilt i) h1P
    rw [hu] at hmem
    have hu1' : V.v (u - 1) < 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.v_sub_one_lt_one_of_teichmuller_sub_teichmuller_mul_mem V P.dist hvb hmem
    have hv : V.v (u * c) = 1 := by rw [map_mul, hu1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.valuation_eq_one_of_sub_one_lt V hc1, one_mul]
    refine ⟨((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one V _).2 hv).unit, ?_, ?_⟩
    · rw [IsUnit.unit_spec]
      have e : u * c - 1 = (u - 1) * c + (c - 1) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ hc1
      rw [map_mul]
      calc V.v (u - 1) * V.v c ≤ V.v (u - 1) * 1 := by gcongr; exact V.le_one _
        _ < 1 := by rw [mul_one]; exact hu1'
    · rw [IsUnit.unit_spec, ← mul_assoc, ← hu]
      exact h1Q
  choose γ hγ1 hγ using hγ
  refine ⟨(ε, ψ, γ), hε, ?_, hγ1, ?_, fun s => ?_, hγ⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < V.v S.ρ
    rw [← hdψ, hind, ← hr]
    exact hd
  · show Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h)} = _
    rw [← S.phi, hspan, hjQ]
  · obtain ⟨h, hη⟩ := hj'.2.2 s
    refine ⟨h, Eq.trans hη.symm ?_⟩
    congr 1
    apply Ideal.Quotient.eq.mpr
    rw [← hjQ]
    exact hdiff s

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerDifference.OpenMovesArePolydiscPoints
