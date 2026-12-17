import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def SeminormsRealizedByUntilts {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (κ : Type u) [Field κ] [CharP κ p] : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ),
    FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (R : Type u) [CommRing R] [Algebra Λ R] [Algebra.FiniteType Λ R] (w : R → ℝ≥0), IsMulUltrametricSeminorm w → (∀ x, w x ≤ 1) →
    w (p : R) < 1 → (∀ i, w (algebraMap Λ R (t i)) < 1) →
    ∃ (ξ : WittVector p O) (η : R →+* UntiltRing V ξ), IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
