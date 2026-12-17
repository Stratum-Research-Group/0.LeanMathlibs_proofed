import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

def ExistsLiftOfPoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (ξ : WittVector p O) (η : S →+* UntiltRing V ξ), IsDistinguished V ξ → η (C.definingEquation p) = 0 →
    (∀ i ∈ C.xs, η (C.coord i) ≠ 0) → untiltRingNorm V ξ (η (∏ i, C.coord i ^ C.α i)) < 1 →
    ∃ (j : S →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C j τ₀ ∧
      (∀ s, Ideal.Quotient.mk _ (j s) = η s) ∧ Ideal.span {j (C.definingEquation p)} = Ideal.span {ξ}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
