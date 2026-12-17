import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_trans {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' j'' : S →+* WittVector p O}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j' j'') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j'' := by
  obtain ⟨ϖ₁, h1, hs1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h
  obtain ⟨ϖ₂, h2, hs2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h'
  have key : ∀ ϖ : O, V.v ϖ₁ ≤ V.v ϖ → V.v ϖ₂ ≤ V.v ϖ → V.v ϖ < 1 →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j'' := by
    intro ϖ hle1 hle2 hlt
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ hlt fun s => ?_
    have hI2 : Ideal.span ({WittVector.teichmuller p ϖ₂, j'' (C.definingEquation p)} : Set (WittVector p O)) ≤
        Ideal.span ({WittVector.teichmuller p ϖ, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V hle2 _, Ideal.subset_span (by simp)⟩
    have hFF : j' (C.definingEquation p) ∈
        Ideal.span ({WittVector.teichmuller p ϖ, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
      have e : j' (C.definingEquation p) = j'' (C.definingEquation p) - (j'' (C.definingEquation p) - j' (C.definingEquation p)) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (hI2 (hs2 (C.definingEquation p)))
    have hI1 : Ideal.span ({WittVector.teichmuller p ϖ₁, j' (C.definingEquation p)} : Set (WittVector p O)) ≤
        Ideal.span ({WittVector.teichmuller p ϖ, j'' (C.definingEquation p)} : Set (WittVector p O)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V hle1 _, hFF⟩
    have e : j'' s - j s = (j'' s - j' s) + (j' s - j s) := by ring
    rw [e]
    exact Ideal.add_mem _ (hI2 (hs2 s)) (hI1 (hs1 s))
  rcases le_total (V.v ϖ₁) (V.v ϖ₂) with hle | hle
  · exact key ϖ₂ hle le_rfl h2
  · exact key ϖ₁ le_rfl hle h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j' j :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ hj)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j' τ' hj') h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum
