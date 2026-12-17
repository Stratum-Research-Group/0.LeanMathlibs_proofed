import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ChartLiftOfAlgHom
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.UntiltTubeMembership
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallSupNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestrictionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniquenessSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ClosedMoveOfPolydiscPoint
open scoped BigOperators
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.polydiscPointToClosedMove_of_normEvalEqOneAtBallPoint {k : Type u} [CommRing k] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ToricChartLeLaurentSubalgebra k) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsLaurentRepresentation k) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.NormEvalEqOneAtBallPoint k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscPointToClosedMove k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ N l X' hp hb P hP S q hq ξ hξ hspan e he
  obtain ⟨M, hM⟩ := hloc
  have : IsNoetherianRing k := IsLocalization.isNoetherianRing M k inferInstance
  have hBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hBase)
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k
  have hRL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v := hR ⟨M, hM⟩ K K' p O V hac hCy F₀ N l X' hp hb P hP S
  obtain ⟨E, hE⟩ := hL ⟨M, hM⟩ K K' p O V hac hCy F₀ N l X' hp hb P hP S
  obtain ⟨-, hdom, -, -, -, -, hle1⟩ := hCy ξ hξ
  haveI := hdom
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy S.lift (∏ i, S.c.C.coord i ^ S.c.C.α i)
    simp only [IsScalarTower.coe_toAlgHom'] at e
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.untiltIdealNorm_boundaryIdeal_eq_seminorm_of_isLiftOf hBase hPt hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP
      S.lift, e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi)]
  have hr : Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  obtain ⟨hlψ, hdψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J q.1 q.2.1 S.lift.2.1 S.powerSeriesExt_compatible hq.1
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V S.j (q.2.1.toRingHom.comp S.J) := fun s => by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.v_constantCoeff_apply_sub_constantCoeff_lt_one V hq.1 (S.J s)
    rw [S.powerSeriesExt_compatible.1 s] at h
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact h
  have hle : ∀ a : S.toricChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((e.comp (Subalgebra.inclusion hRL)) a) ≤ 1 := by
    intro a
    have hmem : q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {ξ} := hspan ▸ Ideal.mem_span_singleton_self _
    have h := hE a a.2 (hRL a.2) q hq.1 ξ hξ hmem e.toRingHom he
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.comp_inclusion_apply]
    exact (hle1 _).2 ⟨_, h.symm⟩
  have hf1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((e.comp (Subalgebra.inclusion hRL)) ⟨S.f, S.fT⟩) = 1 := by
    have hmem : q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {ξ} := hspan ▸ Ideal.mem_span_singleton_self _
    have h := hF ⟨M, hM⟩ K K' p O V hac hCy F₀ N l X' hp hb P hP S q hq.1 ξ hξ hmem e.toRingHom he (hRL S.fT)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.comp_inclusion_apply]
    exact h
  have hQt := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_mem_untiltTube S hRL ξ hξ e hBase hPt hT hCy he hlψ hle hf1
  have hfU := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isUnitIn_ofAlgHom_support_homogeneousElement S hRL ξ hξ e hCy hf1
  have hlQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isChartLift_ofAlgHom S hRL ξ hξ e hCy he hlψ
  have hRaQ : S.toricChartRing ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _
  have htilt : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))) (X'.v i) (S.vb i * (q.2.2 i : O)) :=
    fun i => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.var_mem X' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_support_mem_space S hRL ξ hξ e hfU) i,
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_of_mem_laurentSubalgebra S hRL ξ hξ e _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.var_mem_laurentSubalgebra S.c X'.v i)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isEvalAt_apply_var S ξ e he i _)⟩
  have hγ : ∀ i, V.v (q.2.2 i : O) = 1 := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one V _).1 (Units.isUnit _)
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL)), rfl, ⟨hP, hQt, ?_, fun i => ?_⟩,
    ⟨hspan, fun s => ⟨hRaQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S s), (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_of_mem_laurentSubalgebra S hRL ξ hξ e _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v s)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isEvalAt_apply_sectionToField S ξ e he s _)⟩, htilt⟩,
    hRaQ, ?_, ?_, ?_⟩
  · exact ⟨S.c, S.j, _, S.τ, S.τ, S.lift, hlQ, hsc, by
      rw [if_neg Bool.false_ne_true, hdψ, hr]; exact hq.2⟩
  · exact ⟨S.vb i, q.2.2 i, S.tilt i, htilt i, by rw [if_neg Bool.false_ne_true]; exact hγ i⟩
  · intro e' he' a _ hQ hLa
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_of_mem_laurentSubalgebra S hRL ξ hξ e hQ hLa]
    have h := DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.eq_of_isEvalAt ⟨M, hM⟩ V S.c S.J S.vb X'.v q ξ e.toRingHom e' he he') ⟨a, hLa⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact h
  · intro hinj
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt S.toricChartRing (RingHom.ker (e.comp (Subalgebra.inclusion hRL))) = ⊤
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.localizationAt_bot_eq_top S.chart.2.1 (eq_bot_iff.2 fun a ha => (Ideal.mem_bot).2 (Subtype.ext ?_))
    have h := RingHom.mem_ker.1 ha
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.comp_inclusion_apply] at h
    exact hinj a a.2 (hRL a.2) h
  · intro hrad hγ1
    exact ⟨hP, hQt, ⟨S.c, S.j, _, S.τ, S.τ, S.lift, hlQ, hsc, by
      rw [if_pos rfl, hdψ, hr]; exact hrad⟩,
      fun i => ⟨S.vb i, q.2.2 i, S.tilt i, htilt i, by rw [if_pos rfl]; exact hγ1 i⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ClosedMoveOfPolydiscPoint
