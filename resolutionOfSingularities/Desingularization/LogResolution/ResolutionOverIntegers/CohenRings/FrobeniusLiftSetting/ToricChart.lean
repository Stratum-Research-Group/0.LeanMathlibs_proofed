import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Etale.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u w
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

def IsToricPolynomialCompatible {S : Type w} [CommRing S] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c N : ℕ)
    (χ : Multiplicative Q →* S) (y : Fin c → S) (φ : ToricPolynomialRing (ZMod N) Q c →+* S ⧸ Ideal.span {(N : S)}) : Prop :=
  (∀ q : Q, φ (toricMonomial (ZMod N) Q c q) = Ideal.Quotient.mk _ (χ (Multiplicative.ofAdd q))) ∧
    ∀ i, φ (MvPolynomial.X i) = Ideal.Quotient.mk _ (y i)

structure ToricFPair (p : ℕ) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (S : Type w) [CommRing S] where
  toric : IsToric Q
  χ : Multiplicative Q →* S
  y : Fin c → S
  noeth : IsNoetherianRing S
  ptf : ∀ s : S, (p : S) * s = 0 → s = 0
  complete : IsAdicComplete (Ideal.span {(p : S)}) S
  ffin : ∃ F : S ⧸ Ideal.span {((p : ℕ) : S)} →+* S ⧸ Ideal.span {((p : ℕ) : S)}, (∀ x, F x = x ^ p) ∧ F.Finite
  flat1 : ∃ φ : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)}, IsToricPolynomialCompatible Q c p χ y φ ∧ φ.Flat
  fe : ∀ n : ℕ, 0 < n → ∃ φ : ToricPolynomialRing (ZMod (p ^ n)) Q c →+* S ⧸ Ideal.span {((p ^ n : ℕ) : S)},
    IsToricPolynomialCompatible Q c (p ^ n) χ y φ ∧ φ.FormallyEtale

structure ToricChart (p : ℕ) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (S : Type w) [CommRing S]
    extends ToricFPair p Q c S where
  α : Q
  αint : IsInterior Q (α : Fin r → ℤ)
  g : S
  isAdicComplete_span_p_interiorCharacter : IsAdicComplete (Ideal.span {(p : S), χ (Multiplicative.ofAdd α)}) S

namespace ToricChart
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

def interiorCharacter (T : ToricChart p Q c S) : S := T.χ (Multiplicative.ofAdd T.α)

noncomputable def definingElement (T : ToricChart p Q c S) : S := (p : S) - T.interiorCharacter * T.g
end ToricChart

structure ToricFChartOf {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricChart p Q c S)
    (R : Type u) [CommRing R] (πI : Ideal R) where
  ι : R →+* S ⧸ Ideal.span {T.definingElement}
  hπ : πI.map ι = Ideal.span {Ideal.Quotient.mk _ T.interiorCharacter}
  modπ : ∀ m : ℕ, (∀ s : S, ∃ x : R, ∃ z : S,
      Ideal.Quotient.mk _ s - ι x = Ideal.Quotient.mk _ (T.interiorCharacter ^ m * z)) ∧
    ∀ x : R, (∃ z : S, ι x = Ideal.Quotient.mk _ (T.interiorCharacter ^ m * z)) → x ∈ πI ^ m
  ch0 : ∀ q : Q, ∃ x : R, ι x = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
