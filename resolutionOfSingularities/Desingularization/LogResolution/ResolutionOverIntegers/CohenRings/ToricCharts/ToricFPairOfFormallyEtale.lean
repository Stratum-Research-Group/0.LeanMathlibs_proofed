import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {p : ℕ} {r : ℕ}

theorem exists_toricFPair_of_isRelativelyPerfect [Fact p.Prime] (hFL : ExistsToricLiftOfFlatRelativelyPerfect.{u} p) (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (hQ : IsToric Q)
    (B : Type u) [CommRing B] [CharP B p] [IsNoetherianRing B] [Algebra (ToricPolynomialRing (ZMod p) Q c) B]
    [CharP (ToricPolynomialRing (ZMod p) Q c) p] (hF : (frobenius B p).Finite) (hflat : Module.Flat (ToricPolynomialRing (ZMod p) Q c) B)
    (hP2 : IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q c) B) :
    ∃ (S : Type u) (_ : CommRing S) (T : ToricFPair p Q c S) (ψ : S ⧸ Ideal.span {(p : S)} ≃+* B),
      (∀ q : Q, ψ (Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))) =
        algebraMap (ToricPolynomialRing (ZMod p) Q c) B (toricMonomial (ZMod p) Q c q)) ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (T.y i)) = algebraMap (ToricPolynomialRing (ZMod p) Q c) B (MvPolynomial.X i) :=
  hFL Q c hQ B hF hflat hP2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
