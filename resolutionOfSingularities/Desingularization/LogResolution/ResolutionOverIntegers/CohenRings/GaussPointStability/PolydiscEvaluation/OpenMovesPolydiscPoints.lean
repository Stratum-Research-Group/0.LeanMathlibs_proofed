import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.MovesFormBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ClosedMoveIsPolydiscPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogCoordSeminorm
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerDifference
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_sub_one_lt_one_of_one_sub_teichmuller_mem (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {u : O}
    (h : 1 - WittVector.teichmuller p u ∈ Ideal.span {ξ}) : V.v (u - 1) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h
  have e := congrArg (WittVector.constantCoeff (p := p) (R := O)) hy
  simp only [map_mul, map_add, map_sub, map_one, map_natCast, CharP.cast_eq_zero, zero_mul,
    add_zero] at e
  have e2 : WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
    WittVector.teichmuller_coeff_zero p a
  have e3 : WittVector.constantCoeff (WittVector.teichmuller p u) = u :=
    WittVector.teichmuller_coeff_zero p u
  rw [e2, e3] at e
  rw [Valuation.map_sub_swap, ← e, map_mul]
  calc V.v (WittVector.constantCoeff y) * V.v a ≤ 1 * V.v a := by gcongr; exact V.le_one _
    _ < 1 := by rw [one_mul]; exact ha

theorem v_sub_one_lt_one_of_teichmuller_sub_teichmuller_mul_mem (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {a u : O}
    (ha : V.v a ≠ 0)
    (h : WittVector.teichmuller p a - WittVector.teichmuller p (a * u) ∈ Ideal.span {ξ}) :
    V.v (u - 1) < 1 := by
  apply v_sub_one_lt_one_of_one_sub_teichmuller_mem V hξ
  have hN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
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
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem teichmuller_sub_teichmuller_mem_span_of_isTiltAt (hCy : UntiltFieldIsValued V) {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t} {x : K'} {a b : O}
    (ha : IsTiltAt P x a) (hb : IsTiltAt P x b) :
    WittVector.teichmuller p a - WittVector.teichmuller p b ∈ Ideal.span {P.ξ} := by
  obtain ⟨h, ha⟩ := ha
  obtain ⟨h', hb⟩ := hb
  obtain ⟨-, hdom, -⟩ := hCy P.ξ P.dist
  have e : algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p a)) =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) := by
    rw [← ha, ← hb]
  exact Ideal.Quotient.eq.mp (IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) e)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerDifference

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem openMovesArePolydiscPoints_of_formalExpansionMap {k : Type u} [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hExistsUniqueFormalExpansionMap : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n : ℕ)
      (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsUniqueFormalExpansionMap p O n S) : OpenMovesArePolydiscPoints k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S Q hQ
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hFrobeniusLiftBase
  have hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hFrobeniusLiftBase
  have hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t := fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t
  have hN : 1 ≤ N := hb.1
  have hu : untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy S.lift (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    simp only [IsScalarTower.coe_toAlgHom'] at e
    rw [OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hBase hPt hT (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k)
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP S.lift]
    rw [show ((∏ i, S.c.xA i ^ S.c.C.α i : S.c.A) : K) = ((boundaryMonomial S.c : S.c.A) : K) from rfl, e]
    exact congrArg (fun x : NNReal => (x : ℝ))
      (UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ
        (fun i hi => UntiltChartLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi))
  have hr : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hr1 : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) < 1 := by
    rw [hr, S.ρval]
    exact pow_lt_one₀ (by positivity) S.lift.2.1.2.2 (by omega)
  obtain ⟨-, -, hball, htilt⟩ := hQ
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := F₀.var.2
  obtain ⟨j', τ', hj', hsc, hd⟩ := hB K K' p O V hac hCy F₀.π F₀.X hsep _ S.c P Q S.j S.τ _ true
    S.lift hr1.le (fun _ => hr1) hball
  rw [if_pos rfl] at hd
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V S.c.C S.j j' < 1 := hd.trans hr1
  obtain ⟨ε, ψ, hε, hspan, hdiff⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V S.c.n S.c.S hac S.c.C S.j j' S.τ τ' S.J S.lift.2.1 hj'.2.1 S.isFormalExpansionMap
      hsc hd1
  obtain ⟨hlψ, hdψ⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ S.lift.2.1 S.isFormalExpansionMap hε
  have hind := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIndependentOfLift V S.c.n S.c.S (hExistsUniqueFormalExpansionMap p O S.c.n S.c.S) hac S.c.C S.j S.j
    j' (ψ.toRingHom.comp S.J) S.τ S.τ τ' S.τ S.lift.2.1 S.lift.2.1 hj'.2.1 hlψ (fun s => by simp)
    (fun s => by
      have h := neg_mem (hdiff s)
      rw [neg_sub] at h
      exact h) hsc hd1
  have hjQ := UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hj'
  have hγ : ∀ i, ∃ g : Oˣ, V.v ((g : O) - 1) < 1 ∧ IsTiltAt Q (X'.v i) (S.vb i * (g : O)) := by
    intro i
    obtain ⟨vb', c, h1P, h1Q, hc1⟩ := htilt i
    rw [if_pos rfl] at hc1
    obtain ⟨u, hu, hu1⟩ :=
      ClosedOpenMoves.exists_eq_mul_valuation_eq_one_of_valuation_eq V (ClosedOpenMoves.valuationEqOfIsTiltAt k K' p O V hCy P (X'.v i) _ _ (S.tilt i) h1P)
    have hvb : V.v (S.vb i) ≠ 0 := by
      have h0 := S.vne i
      rw [LogCoordinateSeminorm.seminorm_eq_v_of_isTiltAt hCy (S.tilt i)] at h0
      exact_mod_cast h0
    have hmem := TeichmullerDifference.teichmuller_sub_teichmuller_mem_span_of_isTiltAt hCy (S.tilt i) h1P
    rw [hu] at hmem
    have hu1' : V.v (u - 1) < 1 := TeichmullerDifference.v_sub_one_lt_one_of_teichmuller_sub_teichmuller_mul_mem V P.dist hvb hmem
    have hv : V.v (u * c) = 1 := by rw [map_mul, hu1, ClosedOpenMoves.valuation_eq_one_of_valuation_sub_one_lt_one V hc1, one_mul]
    refine ⟨((UntiltLocalRing.isUnit_iff_v_eq_one V _).2 hv).unit, ?_, ?_⟩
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
  refine ⟨(ε, ψ, γ), hε, ?_, hγ1, ?_, fun a s hs => ?_, hγ⟩
  · show ballRadius V ε < V.v S.ρ
    rw [← hdψ, hind, ← hr]
    exact hd
  · show Ideal.span {ψ (distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h)} = _
    rw [← S.phi, hspan, hjQ]
  · obtain ⟨h, hη⟩ := hj'.2.2 a s hs
    refine ⟨h, Eq.trans hη.symm ?_⟩
    congr 1
    apply Ideal.Quotient.eq.mpr
    rw [← hjQ]
    exact hdiff s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
