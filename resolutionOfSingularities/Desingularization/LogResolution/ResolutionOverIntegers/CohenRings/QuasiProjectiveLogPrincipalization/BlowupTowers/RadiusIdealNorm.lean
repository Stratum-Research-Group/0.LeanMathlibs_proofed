import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormConstancyOnUnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

def RadiusIdealNormLtOne (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop)
    (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), MonicPolynomialsHaveRoots Vp → WindowHypotheses (p := p) F eqv V T r₀ →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V T P < 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
