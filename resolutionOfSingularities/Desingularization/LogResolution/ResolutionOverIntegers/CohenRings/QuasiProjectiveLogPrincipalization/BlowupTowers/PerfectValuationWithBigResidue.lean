import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.AlgClosedPerfectValuationField
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

universe u

theorem existsPerfectValuationWithBigResidue (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.ExistsPerfectValuationWithBigResidue Λ p κ := by
  obtain ⟨O, i1, i2, i3, V, hAC, hF, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.existsAlgClosedPerfectValuationField p κ (Λ × ULift.{u} ℕ)
  refine ⟨O, i1, i2, i3, V, hAC, hF, ?_⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField
  refine ⟨lt_of_le_of_lt (Cardinal.infinite_iff.1 inferInstance) hc, lt_of_le_of_lt ?_ hc⟩
  exact Cardinal.mk_le_of_injective (f := fun x : Λ => (x, ULift.up 0)) (fun a b h => (Prod.mk.inj h).1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
