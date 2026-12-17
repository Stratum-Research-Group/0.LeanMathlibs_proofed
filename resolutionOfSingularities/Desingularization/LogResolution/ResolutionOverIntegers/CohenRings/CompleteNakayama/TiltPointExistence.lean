import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOverBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TiltIntegralClosureOfNormBound
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint

theorem exists_tiltPoint_liesOver_of_localizationAt (V : PerfectCompleteValuation p O) {kb Kb : Type u} [Field kb] [CharP kb p] [Field Kb] [Algebra kb Kb]
    (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (w : LocalSeminorm kb Kb) (A' : Subalgebra kb Kb) (hA : A'.FG) (q : Ideal A')
    (hR : w.R = localizationAt A' q) : ∃ τP : TiltPoint V kb Kb, τP.LiesOver w := by
  have : IsDomain O := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.isDomain V
  obtain ⟨N, b, hb, hb1, hrep⟩ := exists_bounded_generators_hasFractionRepresentation w A' hA q hR
  obtain ⟨τ, hτ0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PerfectClosureSeminorm.exists_ringHom_eq_of_boundedSeminormsArePullbacks V hF1 N (evalSeminorm w b) (isMulUltrametricSeminorm_evalSeminorm w b hb)
    (fun f => NNReal.coe_le_coe.1 (show w.v (eval b f) ≤ 1 from eval_le_one w b hb hb1 f))
  have hτ : ∀ f, (V.v (tiltRingHom τ f) : ℝ) = w.v (eval b f) := fun f => by
    have h := congrArg NNReal.toReal (hτ0 f)
    exact h.symm
  refine ⟨⟨w.R, toFractionRingHom V w b τ hτ hrep hb, toFractionRingHom_eq_zero_iff V w b τ hτ hrep hb⟩, rfl, fun f => ?_⟩
  by_cases h : f ∈ w.R
  · simp only [TiltPoint.seminorm]
    rw [dif_pos h]
    exact (fractionNorm_toFractionRingHom V w b τ hτ hrep hb ⟨f, h⟩).symm
  · simp only [TiltPoint.seminorm]
    rw [dif_neg h]
    exact w.junk f h

end TiltIntegralClosureOfNormBound

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
