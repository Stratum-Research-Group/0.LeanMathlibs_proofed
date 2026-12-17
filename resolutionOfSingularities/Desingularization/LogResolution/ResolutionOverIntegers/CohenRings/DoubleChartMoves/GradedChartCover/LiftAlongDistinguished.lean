import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

namespace DistinguishedTeichmullerLift
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.DistinguishedTeichmullerLift.exists_teichmuller_mem_span_of_isDistinguished (Vp : PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : IsDistinguished Vp ξ) :
    ∃ ϖ : O, ϖ ≠ 0 ∧ Vp.v ϖ < 1 ∧
      ξ ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have hmem : ∀ ϖ : O, (WittVector.teichmuller p a ∈ Ideal.span
      ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O))) →
      WittVector.teichmuller p a + (p : WittVector p O) * w ∈ Ideal.span
        ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := fun ϖ h =>
    Ideal.add_mem _ h (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  by_cases h0 : a = 0
  · obtain ⟨ϖ, hϖ⟩ := Vp.exists_val (1 / 2) (by norm_num) (by norm_num)
    refine ⟨ϖ, fun h => ?_, ?_, hmem ϖ ?_⟩
    · rw [h, map_zero] at hϖ; norm_num at hϖ
    · rw [hϖ]; norm_num
    · rw [h0, WittVector.teichmuller_zero]; exact Ideal.zero_mem _
  · exact ⟨a, h0, ha, hmem a (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

end DistinguishedTeichmullerLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.DistinguishedTeichmullerLift in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.liftAlongDistinguished : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsWittLiftOfUntiltPoint.{u} := by
  intro p _ O _ _ _ Vp hAC n nB l S SB S₁ _ _ _ C CB B N G ξ hξ η₁
  have hSh := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed Vp hAC ξ hξ
  have hT : ∀ y : UntiltRing Vp ξ, ∃ c : O, y = Ideal.Quotient.mk _ (WittVector.teichmuller p c) := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hSh x
    exact ⟨c, Ideal.Quotient.eq.2 hc⟩
  choose τ hτ using fun i => hT (η₁ (G.ι₁ (C.coord i)))
  choose β hβ using fun b => hT (η₁ (G.bv b))
  obtain ⟨ϖ, h0, h1, hξJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.DistinguishedTeichmullerLift.exists_teichmuller_mem_span_of_isDistinguished Vp ξ hξ
  have hT' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.formalEtaleTarget_wittVector Vp hξ ϖ 0 h0 h1 (by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.span_teichmuller_zero_pair_eq]; exact (Ideal.span_singleton_le_iff_mem _).2 hξJ)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at hT'
  obtain ⟨J, hJη, hJt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalEtaleLiftExists p S₁ (n + nB) _ G.fpair (WittVector p O) _ _ hT' η₁
    (Fin.append (fun i => WittVector.teichmuller p (τ i)) fun b => WittVector.teichmuller p (β b)) (fun i => by
      refine Fin.addCases (fun i => ?_) (fun b => ?_) i
      · simp only [Fin.append_left]; exact (hτ i).symm
      · simp only [Fin.append_right]; exact (hβ b).symm)
  refine ⟨τ, β, J, fun i => ?_, fun b => ?_, fun z => RingHom.congr_fun hJη z⟩
  · simpa only [Fin.append_left] using hJt (Fin.castAdd nB i)
  · simpa only [Fin.append_right] using hJt (Fin.natAdd n b)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
