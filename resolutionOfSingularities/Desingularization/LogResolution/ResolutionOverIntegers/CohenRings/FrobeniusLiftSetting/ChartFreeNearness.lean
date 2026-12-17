import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsChartFreeNear (V : PerfectCompleteValuation p O) {Aa : Type w} [CommRing Aa] (πI : Ideal Aa) (ξP : WittVector p O) (ηP : Aa →+* UntiltRing V ξP)
    (ξQ : WittVector p O) (ηQ : Aa →+* UntiltRing V ξQ) : Prop :=
  ∃ ϖ : O, V.v ϖ < 1 ∧ (∀ x ∈ πI, untiltRingNorm V ξP (ηP x) ≤ V.v ϖ) ∧ (∀ x ∈ πI, untiltRingNorm V ξQ (ηQ x) ≤ V.v ϖ) ∧
    ∀ (a : Aa) (wP wQ : WittVector p O), Ideal.Quotient.mk _ wP = ηP a → Ideal.Quotient.mk _ wQ = ηQ a →
      WittVector.constantCoeff wP - WittVector.constantCoeff wQ ∈ Ideal.span {ϖ}

def ChartFreeNearSymm (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (Aa : Type w) [CommRing Aa] (πI : Ideal Aa) (ξP : WittVector p O) (ηP : Aa →+* UntiltRing V ξP) (ξQ : WittVector p O)
    (ηQ : Aa →+* UntiltRing V ξQ), IsChartFreeNear V πI ξP ηP ξQ ηQ → IsChartFreeNear V πI ξQ ηQ ξP ηP

def ChartNearIffChartFreeNear (V : PerfectCompleteValuation p O) : Prop :=
  UntiltFieldIsValued V →
  ∀ (n : ℕ) (S : Type w) [CommRing S] (C : StrictLogChart p n S) (R : Type u) [CommRing R] (πI : Ideal R) (ch : ChartOfAffine C R πI)
    (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O), IsLift V C j τ₀ → IsLift V C j' τ₀' →
    IsDistinguished V (j (C.definingEquation p)) → IsDistinguished V (j' (C.definingEquation p)) →
    ∀ (ηP : R →+* UntiltRing V (j (C.definingEquation p))) (ηQ : R →+* UntiltRing V (j' (C.definingEquation p))),
      (∀ (r : R) (s : S), Ideal.Quotient.mk _ s = ch.ι r → ηP r = Ideal.Quotient.mk _ (j s)) →
      (∀ (r : R) (s : S), Ideal.Quotient.mk _ s = ch.ι r → ηQ r = Ideal.Quotient.mk _ (j' s)) →
      (IsNear V C j j' ↔ IsChartFreeNear V πI (j (C.definingEquation p)) ηP (j' (C.definingEquation p)) ηQ)

def ChartFreeNearSpanInvariant (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (Aa : Type w) [CommRing Aa] (πI : Ideal Aa) (ξP ξP' : WittVector p O) (h : Ideal.span {ξP} = Ideal.span {ξP'})
    (ηP : Aa →+* UntiltRing V ξP) (ξQ : WittVector p O) (ηQ : Aa →+* UntiltRing V ξQ),
    IsChartFreeNear V πI ξP ηP ξQ ηQ ↔ IsChartFreeNear V πI ξP' ((Ideal.quotEquivOfEq h).toRingHom.comp ηP) ξQ ηQ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
