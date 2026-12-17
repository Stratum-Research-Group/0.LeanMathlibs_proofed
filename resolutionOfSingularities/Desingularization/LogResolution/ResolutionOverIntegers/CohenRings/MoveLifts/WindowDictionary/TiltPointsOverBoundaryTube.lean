import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
namespace TiltLocalSeminorm

def toLocalSeminorm {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb K where
  R := w.R
  v := w.v
  junk := w.junk
  nonneg := w.nonneg
  one := w.one
  mul := w.mul
  add := w.add
  triv := w.triv
  supp := w.supp

end TiltLocalSeminorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint in
theorem existsTiltPointOverBoundaryTube (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : ExistsTiltPointOverBoundaryTube p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy w hw
  have hF1 : BoundedSeminormsArePullbacks Vp kb := hstd.2.2.2.2.1
  have : IsDomain O := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.isDomain Vp
  obtain ⟨hwX, -, -⟩ := hw
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := yy.A.F.var
  rw [hX, Set.mem_iUnion₂] at hwX
  obtain ⟨A, hAs, q, -, hR⟩ := hwX
  obtain ⟨N, b, hb, hb1, hrep⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.exists_bounded_generators_hasFractionRepresentation (TiltLocalSeminorm.toLocalSeminorm w) A (hch A hAs).1 q hR
  obtain ⟨τ, hτ0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PerfectClosureSeminorm.exists_ringHom_eq_of_boundedSeminormsArePullbacks Vp hF1 N (evalSeminorm (TiltLocalSeminorm.toLocalSeminorm w) b) (isMulUltrametricSeminorm_evalSeminorm (TiltLocalSeminorm.toLocalSeminorm w) b hb)
    (fun f => NNReal.coe_le_coe.1 (show (TiltLocalSeminorm.toLocalSeminorm w).v (eval b f) ≤ 1 from eval_le_one (TiltLocalSeminorm.toLocalSeminorm w) b hb hb1 f))
  have hτ : ∀ f, (Vp.v (tiltRingHom τ f) : ℝ) = (TiltLocalSeminorm.toLocalSeminorm w).v (eval b f) := fun f => by
    have h := congrArg NNReal.toReal (hτ0 f)
    exact h.symm
  refine ⟨⟨w.R, toFractionRingHom Vp (TiltLocalSeminorm.toLocalSeminorm w) b τ hτ hrep hb, toFractionRingHom_eq_zero_iff Vp (TiltLocalSeminorm.toLocalSeminorm w) b τ hτ hrep hb⟩, rfl, fun f => ?_⟩
  by_cases h : f ∈ w.R
  · simp only [TiltPoint.seminorm]
    rw [dif_pos h]
    exact (fractionNorm_toFractionRingHom Vp (TiltLocalSeminorm.toLocalSeminorm w) b τ hτ hrep hb ⟨f, h⟩).symm
  · simp only [TiltPoint.seminorm]
    rw [dif_neg h]
    exact w.junk f h

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
