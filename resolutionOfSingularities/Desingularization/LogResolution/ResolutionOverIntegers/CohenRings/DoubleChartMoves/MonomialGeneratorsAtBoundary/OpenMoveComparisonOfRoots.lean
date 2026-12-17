import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ReadingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallOfOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzClosedMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearPointMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts (IsMoveLift)

universe u

namespace NearTeichmullerApproximation
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_sub_mem_span_p_teichmuller_of_isNear (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j j' : S →+* WittVector p O) (hD : IsDistinguished V (j' (C.definingEquation p))) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') :
    ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s, j' s - j s ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
  obtain ⟨ϖ, hϖ, hs⟩ := h
  obtain ⟨a, w, ha, -, hξ⟩ := id hD
  obtain ⟨ϖ₀, -, h1, hda, ⟨c, hc⟩⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V a ϖ ha hϖ
  have hξJ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.mem_span_p_teichmuller_of_eq_add_mul hξ hda
  refine ⟨ϖ₀, h1, fun s => ?_⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hs s)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h2 : y * WittVector.teichmuller p ϖ - (j' s - j s) ∈ Ideal.span {j' (C.definingEquation p)} := by
    rw [← Ideal.Quotient.eq, map_mul, map_sub]; exact hy
  have h3 : y * WittVector.teichmuller p ϖ ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have h4 := (Ideal.span_le.2 (Set.singleton_subset_iff.2 hξJ)) h2
  have h5 := Ideal.sub_mem _ h3 h4
  rwa [sub_sub_cancel] at h5

end NearTeichmullerApproximation

theorem openMove_comparison_of_monicPolynomialsHaveRoots {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
    [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}
    (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ)
    (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (hN : 1 ≤ N) (hAC : MonicPolynomialsHaveRoots Vp) (hCy : UntiltFieldIsValued Vp) :
    OpenMoveHasMoveLift p F₀ N X' V Vp := by
  intro cB P Q jB τB _ hL hM
  obtain ⟨hPt, -, hball, -⟩ := hM
  simp only at hball
  have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' cB hL hPt
  have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := by rw [hpi]; exact NNReal.coe_nonneg _
  have hr : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N) ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact pow_le_one₀ hu0 hPt.2.2.2.le
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := fun R hR R' hR' O' hO d d' => F₀.var.2 R hR R' hR' O' hO d d'
  obtain ⟨jQ, τQ, hLQ, hsc, hd⟩ := hBR K K' p O Vp hAC hCy F₀.π F₀.X hsep _ cB P Q jB τB _ true hL hr
    (fun h => by cases h) hball
  rw [if_pos rfl] at hd
  rw [hpi, ← NNReal.coe_pow, Real.toNNReal_coe] at hd
  obtain ⟨β, hβ, j', hmv, hcong⟩ := nearPointIsMove Vp cB.n cB.S hAC cB.C N jB jQ τB τQ hN hL.2.1 hLQ.2.1 hsc hd
  have hl' := MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift Vp cB.C N hN jB j' τB β hL.2.1 hmv
  refine ⟨β, j', τB, hβ, ⟨NearTeichmullerApproximation.exists_sub_mem_span_p_teichmuller_of_isNear Vp cB.C jB j' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp _ _ cB.C j' τB hl') hmv.1, hmv.2⟩,
    hLQ.1, hl', fun a s hs => ?_⟩
  obtain ⟨h, he⟩ := hLQ.2.2 a s hs
  refine ⟨h, ?_⟩
  have hm : Ideal.Quotient.mk (Ideal.span {Q.ξ}) (j' s) = Ideal.Quotient.mk (Ideal.span {Q.ξ}) (jQ s) := by
    rw [Ideal.Quotient.eq, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.span_untiltGenerator_eq_of_isChartLift hLQ]
    exact hcong s
  rw [hm]
  exact he

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
