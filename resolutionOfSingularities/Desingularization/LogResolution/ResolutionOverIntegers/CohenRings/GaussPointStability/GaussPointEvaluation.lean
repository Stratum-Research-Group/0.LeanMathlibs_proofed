import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartRingPolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence



namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
universe u

variable {k : Type u} [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation.gaussPointEvaluation_of_restricted [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation.ChartRingClosedMovesArePolydiscPoints k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.ClosedMovesArePolydiscPoints k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hac hCy F₀ N l X' hb hbig P hP
  classical
  obtain ⟨n, π₀, ρ, h, Ra, E, hπ, hρ0, hρ1, hRa, hi, hii, hiii, hiv, hden⟩ :=
    H K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hac hCy F₀ N l X' hb hbig P hP
  have hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t := fun mt t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t
  let rep : K' → K' := fun f =>
    if f ∈ Ra then f else if hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f then (hden f hf).choose else 0
  have rep_mem : ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f → rep f ∈ Ra := by
    intro f hf
    by_cases hm : f ∈ Ra
    · simp only [rep, if_pos hm]; exact hm
    · simp only [rep, if_neg hm, dif_pos hf]; exact (hden f hf).choose_spec.1
  have rep_ne : ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f → f ≠ 0 → rep f ≠ 0 := by
    intro f hf hf0
    by_cases hm : f ∈ Ra
    · simp only [rep, if_pos hm]; exact hf0
    · simp only [rep, if_neg hm, dif_pos hf]
      obtain ⟨-, s, -, hs0, hfs, -⟩ := (hden f hf).choose_spec
      rw [← hfs]; exact mul_ne_zero hf0 hs0
  have rep_v : ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f → ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false → Q.seminorm f = Q.seminorm (rep f) := by
    intro f hf Q hQ
    by_cases hm : f ∈ Ra
    · simp only [rep, if_pos hm]
    · simp only [rep, if_neg hm, dif_pos hf]
      obtain ⟨-, s, hsR, -, hfs, hs1⟩ := (hden f hf).choose_spec
      obtain ⟨R, hR, hc⟩ := hQ.2.1.2.2.1
      have hfQ : f ∈ Q.R := hc.1 (hf Q hQ R hR hc)
      have hsQ : s ∈ Q.R := hc.1 (hRa s hsR Q hQ R hR hc)
      rw [← hfs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_mul hT hCy Q hfQ hsQ, hs1 Q hQ, mul_one]
  refine ⟨n, π₀, ρ, h, fun f => E (rep f), hπ, hρ0, hρ1, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨q, hq1, hq2, hv⟩ := hi Q hQ
    exact ⟨q, hq1, hq2, fun f hf => by rw [rep_v f hf Q hQ]; exact hv _ (rep_mem f hf)⟩
  · intro q hq1 hq2 hq3
    have hq3' : ∀ a ∈ Ra, a ≠ 0 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.laurentNormAt V π₀ h (E a) q ≠ 0 := by
      intro a ha ha0
      have := hq3 a (hRa a ha) ha0
      simpa only [rep, if_pos ha] using this
    obtain ⟨Q, hQ, hQR, hv⟩ := hii q hq1 hq2 hq3'
    exact ⟨Q, hQ, hQR, fun f hf => by rw [rep_v f hf Q hQ]; exact hv _ (rep_mem f hf)⟩
  · intro q hq1 hq2 hq3
    obtain ⟨Q, hQ, hv⟩ := hiii q hq1 hq2 hq3
    exact ⟨Q, hQ, fun f hf => by
      rw [rep_v f hf Q (GaussPoint.isMove_closed_of_isMove_open hQ)]; exact hv _ (rep_mem f hf)⟩
  · intro f hf hf0
    exact hiv _ (rep_mem f hf) (rep_ne f hf hf0)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscPointEvaluation
