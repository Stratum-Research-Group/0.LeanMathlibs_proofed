import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Mathlib.RingTheory.EssentialFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

def CompleteSeminormIsUntiltNorm {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (cc : Ideal R), (p : R) ∈ cc → IsAdicComplete cc R →
    ∀ [Algebra κ (R ⧸ cc)] [Algebra.EssFiniteType κ (R ⧸ cc)] (w : R → ℝ≥0), IsMulUltrametricSeminorm w → (∀ x, w x ≤ 1) →
      (∀ x ∈ cc, w x < 1) →
      ∃ (ξ : WittVector p O) (η : R →+* UntiltRing V ξ), IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
