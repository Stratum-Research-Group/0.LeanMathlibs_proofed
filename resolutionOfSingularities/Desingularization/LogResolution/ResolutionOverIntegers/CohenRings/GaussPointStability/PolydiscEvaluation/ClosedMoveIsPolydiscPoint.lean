import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

theorem closedMoveIsPolydiscPoint_of_formalExpansionMap {k : Type u} [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hGG : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n : ℕ) (S : Type u)
      [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsUniqueFormalExpansionMap p O n S) : ClosedMoveIsPolydiscPoint k := by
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
      (UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => UntiltChartLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi))
  have hr : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hr1 : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) < 1 := by
    rw [hr, S.ρval]
    exact pow_lt_one₀ (by positivity) S.lift.2.1.2.2 (by omega)
  obtain ⟨-, -, hball, htilt⟩ := hQ
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := F₀.var.2
  obtain ⟨j', τ', hj', hnear, hd⟩ := hB K K' p O V hac hCy F₀.π F₀.X hsep _ S.c P Q S.j S.τ _ false S.lift
    hr1.le (fun _ => hr1) hball
  rw [if_neg Bool.false_ne_true] at hd
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V S.c.C S.j j' < 1 := hd.trans_lt hr1
  obtain ⟨ε, ψ, hε, hspan, hdiff⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V S.c.n S.c.S hac S.c.C S.j j' S.τ τ' S.J S.lift.2.1 hj'.2.1 S.isFormalExpansionMap hnear hd1
  obtain ⟨hlψ, hdψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ S.lift.2.1 S.isFormalExpansionMap hε
  have hind := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIndependentOfLift V S.c.n S.c.S (hGG p O S.c.n S.c.S) hac S.c.C S.j S.j j'
    (ψ.toRingHom.comp S.J) S.τ S.τ τ' S.τ S.lift.2.1 S.lift.2.1 hj'.2.1 hlψ (fun s => by simp) (fun s => by
      have h := neg_mem (hdiff s)
      rw [neg_sub] at h
      exact h) hnear hd1
  have hjQ := UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hj'
  have hγ : ∀ i, ∃ g : Oˣ, IsTiltAt Q (X'.v i) (S.vb i * (g : O)) := by
    intro i
    obtain ⟨vb', c, h1P, h1Q, hc1⟩ := htilt i
    rw [if_neg Bool.false_ne_true] at hc1
    obtain ⟨u, hu, hu1⟩ := ClosedOpenMoves.exists_eq_mul_valuation_eq_one_of_valuation_eq V (ClosedOpenMoves.valuationEqOfIsTiltAt k K' p O V hCy P (X'.v i) _ _ (S.tilt i) h1P)
    have hv : V.v (u * c) = 1 := by rw [map_mul, hu1, hc1, one_mul]
    refine ⟨((UntiltLocalRing.isUnit_iff_v_eq_one V _).2 hv).unit, ?_⟩
    rw [IsUnit.unit_spec, ← mul_assoc, ← hu]
    exact h1Q
  choose γ hγ using hγ
  refine ⟨(ε, ψ, γ), ⟨hε, ?_⟩, ?_, fun a s hs => ?_, hγ⟩
  · show ballRadius V ε ≤ V.v S.ρ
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
