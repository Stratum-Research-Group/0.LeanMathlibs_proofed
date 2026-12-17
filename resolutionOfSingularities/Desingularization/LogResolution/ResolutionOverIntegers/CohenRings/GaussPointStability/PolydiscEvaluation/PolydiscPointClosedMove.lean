import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPointEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CompletedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenBallConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallPointNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
universe u

theorem polydiscPointIsClosedMove_of_evalParameterNormLtOne {k : Type u} [CommRing k] [IsLocalRing k] (hR : ChartRingLeLaurentSubalgebra k) (hL : ExistsLaurentRepresentation k) (hF : NormEqOneOnOpenPolydisc k)
    (hAdm : EvalParameterNormLtOne k) : PolydiscPointIsClosedMove k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S q hq ξ hξ hspan
    e he
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hFrobeniusLiftBase
  have hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hFrobeniusLiftBase
  have hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t := fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t
  have hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S
  obtain ⟨E, hE⟩ := hL K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S
  obtain ⟨hnO, hdom, -, -, -, hOC, hle1⟩ := hCy ξ hξ
  haveI := hdom
  have hu : untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e1 := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy S.lift (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    simp only [IsScalarTower.coe_toAlgHom'] at e1
    rw [OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hBase hPt hT (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP
      S.lift]
    rw [show ((∏ i, S.c.xA i ^ S.c.C.α i : S.c.A) : K) = ((boundaryMonomial S.c : S.c.A) : K) from rfl, e1]
    exact congrArg (fun x : NNReal => (x : ℝ))
      (UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => UntiltChartLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi))
  have hr : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  obtain ⟨hlψ, hdψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J q.1 q.2.1 S.lift.2.1 S.isFormalExpansionMap hq.1
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V S.c.C S.j (q.2.1.toRingHom.comp S.J) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear V S.c.n S.c.S S.c.C S.j S.J q.1 q.2.1 S.isFormalExpansionMap hq.1
  have hmem : q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} := hspan ▸ Ideal.mem_span_singleton_self _
  have hle : ∀ a : S.chartRing, untiltFieldNorm V ξ (evalChartRing S hRL ξ e a) ≤ 1 := by
    intro a
    have h := hE a a.2 (hRL a.2) q hq.1 ξ hξ hmem e he
    rw [show evalChartRing S hRL ξ e a = e ⟨a, hRL a.2⟩ from comp_inclusion_apply hRL e a]
    exact (hle1 _).2 ⟨_, h.symm⟩
  have hf1 : untiltFieldNorm V ξ (evalChartRing S hRL ξ e ⟨S.f, S.fT⟩) = 1 := by
    have h := hF K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S q hq.1 ξ hξ hmem e he (hRL S.fT)
    rw [show evalChartRing S hRL ξ e ⟨S.f, S.fT⟩ = e ⟨S.f, hRL S.fT⟩ from comp_inclusion_apply hRL e _]
    exact h
  have hadm : ∀ i, untiltFieldNorm V ξ (evalChartRing S hRL ξ e (algebraMap k S.chartRing (t₀ i))) < 1 := by
    intro i
    have h2 : (⟨((algebraMap k S.chartRing (t₀ i) : S.chartRing) : K'), hRL (algebraMap k S.chartRing (t₀ i)).2⟩ : laurentSubalgebra (k := k) S.c X'.v) =
        algebraMap k (laurentSubalgebra (k := k) S.c X'.v) (t₀ i) := Subtype.ext rfl
    rw [show evalChartRing S hRL ξ e (algebraMap k S.chartRing (t₀ i)) = e ⟨_, hRL (algebraMap k S.chartRing (t₀ i)).2⟩ from comp_inclusion_apply hRL e _, h2]
    exact hAdm K K' p O V t₀ F₀ N l X' P S q hq.1 ξ hξ hmem e he i
  have hbdd : ∀ c : k, untiltFieldNorm V ξ (evalChartRing S hRL ξ e (algebraMap k S.chartRing c)) ≤ 1 := by
    intro c
    have hs : toExtensionField (K' := K') S.c (algebraMap k S.c.A c) ∈ laurentSubalgebra (k := k) S.c X'.v := toExtensionField_mem_laurentSubalgebra S.c X'.v _
    have h1 : evalChartRing S hRL ξ e (algebraMap k S.chartRing c) = e ⟨_, hs⟩ := (comp_inclusion_apply hRL e _).trans
      (congrArg e (Subtype.ext (by simp only [toExtensionField, Subalgebra.coe_algebraMap]; exact IsScalarTower.algebraMap_apply k K K' c)))
    rw [h1, he.1 _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.liftFromChartRing S.c _) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.mk_liftFromChartRing S.c _) hs, hOC, hnO]
    exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.1 _
  have hQt := pointOfEval_mem_untiltTube S hRL ξ hξ e hadm hbdd hBase hPt hT hCy he hlψ hle hf1
  have hfU := isUnitIn_pointOfEval_support_homogeneousElement S hRL ξ hξ e hadm hbdd hCy hf1
  have hlQ := isChartLift_pointOfEval S hRL ξ hξ e hadm hbdd hCy he hlψ
  have hRaQ : S.chartRing ≤ (pointOfEval S hRL ξ hξ e hadm hbdd).R := le_localizationAt _ _
  have htilt : ∀ i, IsTiltAt (pointOfEval S hRL ξ hξ e hadm hbdd) (X'.v i) (S.vb i * (q.2.2 i : O)) :=
    fun i => ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.var_mem X' (pointOfEval_support_mem_space S hRL ξ hξ e hadm hbdd hfU) i,
      (pointOfEval_eval_of_mem_laurentSubalgebra S hRL ξ hξ e hadm hbdd _ (var_mem_laurentSubalgebra S.c X'.v i)).trans (he.2 i _)⟩
  have hγ : ∀ i, V.v (q.2.2 i : O) = 1 := fun i => (UntiltLocalRing.isUnit_iff_v_eq_one V _).1 (Units.isUnit _)
  refine ⟨pointOfEval S hRL ξ hξ e hadm hbdd, rfl, ⟨hP, hQt, ?_, fun i => ?_⟩,
    ⟨hspan, fun a s hs => ⟨hRaQ (toExtensionField_mem_chartRing S a), (pointOfEval_eval_of_mem_laurentSubalgebra S hRL ξ hξ e hadm hbdd _ (toExtensionField_mem_laurentSubalgebra S.c X'.v a)).trans (he.1 a s hs _)⟩,
      htilt⟩, hRaQ, ?_, ?_, ?_⟩
  · exact ⟨S.c, S.j, _, S.τ, S.τ, S.lift, hlQ, hsc, by
      rw [if_neg Bool.false_ne_true, hdψ, hr]; exact hq.2⟩
  · exact ⟨S.vb i, q.2.2 i, S.tilt i, htilt i, by rw [if_neg Bool.false_ne_true]; exact hγ i⟩
  · intro e' he' a _ hQ hLa
    rw [pointOfEval_eval_of_mem_laurentSubalgebra S hRL ξ hξ e hadm hbdd hQ hLa]
    exact DFunLike.congr_fun (isEvalAt_unique V S.c S.J S.vb X'.v q ξ e e' he he') ⟨a, hLa⟩
  · intro hinj
    show localizationAt S.chartRing (RingHom.ker (evalChartRing S hRL ξ e)) = ⊤
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.localizationAt_bot_eq_top S.chart.2.1 (eq_bot_iff.2 fun a ha => (Ideal.mem_bot).2 (Subtype.ext ?_))
    have h := RingHom.mem_ker.1 ha
    rw [show evalChartRing S hRL ξ e a = e ⟨a, hRL a.2⟩ from comp_inclusion_apply hRL e a] at h
    exact hinj a a.2 (hRL a.2) h
  · intro hrad hγ1
    exact ⟨hP, hQt, ⟨S.c, S.j, _, S.τ, S.τ, S.lift, hlQ, hsc, by
      rw [if_pos rfl, hdψ, hr]; exact hrad⟩,
      fun i => ⟨S.vb i, q.2.2 i, S.tilt i, htilt i, by rw [if_pos rfl]; exact hγ1 i⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
