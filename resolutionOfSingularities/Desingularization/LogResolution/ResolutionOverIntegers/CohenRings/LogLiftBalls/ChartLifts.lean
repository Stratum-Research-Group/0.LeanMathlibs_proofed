import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompleteSeminormUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LiftOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ChartLiftsUniquely (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (D : Type u) [CommRing D] (dd I : Ideal D), FormalEtaleTarget p dd I →
    ∀ (φ : MvPolynomial (Fin n) ℤ →+* D) (η₀ : S →+* D ⧸ I),
      η₀.comp C.τ = (Ideal.Quotient.mk I).comp φ →
      ∃! η : S →+* D, η.comp C.τ = φ ∧ (Ideal.Quotient.mk I).comp η = η₀

def ChartMapEqOfCongrTeichmuller (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (ξ : WittVector p O) (η η' : S →+* UntiltRing V ξ), IsDistinguished V ξ →
    (∀ i, η (C.coord i) = η' (C.coord i)) →
    (∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s, η s - η' s ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ)}) → η = η'

def LogLiftContractsDistance (V : PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' jQ : S' →+* WittVector p O)
    (τ' τQ : Fin n' → O),
    IsLift V C' j' τ' → IsLift V C' jQ τQ → IsNear V C' j' jQ → chartDistance V C' j' jQ < 1 →
    IsNear V C (j'.comp L.Φ) (jQ.comp L.Φ) ∧ chartDistance V C (j'.comp L.Φ) (jQ.comp L.Φ) ≤ chartDistance V C' j' jQ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
