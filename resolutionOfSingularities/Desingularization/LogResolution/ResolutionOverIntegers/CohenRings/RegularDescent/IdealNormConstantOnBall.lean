import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (IsSncInvariantOpen frameBoundaryIdeal)
universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def IdealNormConstantOnBall : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsCoherentIdeal V I →
    ∀ (P : UntiltPoint Vp Λ K t) (r : ℝ), r ≤ 1 → r < untiltIdealNorm V I P → ∀ Q : UntiltPoint Vp Λ K t,
      InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true → untiltIdealNorm V I Q = untiltIdealNorm V I P

end

end UnitBallSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
