import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ExtendedReesAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ToricChart
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
open IsLocalRing

universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

def FlatOfFlatModRegularElement : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] (x : R),
    IsSMulRegular R x → IsSMulRegular S (algebraMap R S x) → algebraMap R S x ∈ Ideal.jacobson (⊥ : Ideal S) →
    Module.Flat (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {x}).map (algebraMap R S)) → Module.Flat R S

def FlatOfFlatOverBaseAndClosedFiber : Prop :=
  ∀ (A : Type u) (B : Type v) (C : Type w) [CommRing A] [CommRing B] [CommRing C] [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)] [Module.Flat A B] [Module.Flat A C],
    Module.Flat (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (C ⧸ ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B C)) → Module.Flat B C

def FlatOfFormallySmoothNoetherian : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [IsNoetherianRing B],
    Algebra.FormallySmooth A B → Module.Flat A B

def RingKrullDimEqAddClosedFiberOfFlat : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
    ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B))

def CotangentSpaceToKaehlerInjective (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra (ZMod p) A] (x : A), x ∈ maximalIdeal A →
    ((1 : ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D (ZMod p) A x) : TensorProduct A (ResidueField A) (Ω[A⁄ZMod p])) = 0 →
      x ∈ maximalIdeal A ^ 2

def FrobeniusTwist (_p : ℕ) (R : Type*) : Type _ := R

instance instCommRingFrobeniusTwist (p : ℕ) (R : Type*) [CommRing R] : CommRing (FrobeniusTwist p R) := inferInstanceAs (CommRing R)

noncomputable instance instAlgebraFrobeniusTwist (p : ℕ) [Fact p.Prime] (A : Type*) (B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [CharP B p] : Algebra A (FrobeniusTwist p B) := ((frobenius B p).comp (algebraMap A B)).toAlgebra

def IsRelativelyPerfect (p : ℕ) [Fact p.Prime] (A : Type*) (B : Type*) [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p] :
    Prop :=
  ∃ ρ : TensorProduct A B (FrobeniusTwist p A) →+* B,
    (∀ b : B, ∀ a : A, ρ (b ⊗ₜ[A] (a : FrobeniusTwist p A)) = b ^ p * algebraMap A B a) ∧ Function.Bijective ρ

def FormallyEtaleOfRelativelyPerfect (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p] [IsNoetherianRing B],
    (Module.Flat A B ∨ (frobenius A p).Flat) → IsRelativelyPerfect p A B → Algebra.FormallyEtale A B

def RegularOfFlatFormallyEtaleOverRegular : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [IsNoetherianRing B],
    (∀ (P : Ideal A) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P)) →
    Module.Flat A B → Algebra.FormallyEtale A B →
    ∀ (P : Ideal B) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P)

def ExistsToricLiftOfFlatRelativelyPerfect (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q →
  ∀ (B : Type u) [CommRing B] [CharP B p] [IsNoetherianRing B] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B]
    [CharP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) p],
    (frobenius B p).Finite →
    Module.Flat (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B → IsRelativelyPerfect p (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B →
    ∃ (S : Type u) (_ : CommRing S) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ToricFPair p Q c S) (ψ : S ⧸ Ideal.span {(p : S)} ≃+* B),
      (∀ q : Q, ψ (Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))) =
        algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (ZMod p) Q c q)) ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (T.y i)) = algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B (MvPolynomial.X i)

def EtaleRadicialAlgebraMapBijective (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (C B : Type u) [CommRing C] [CommRing B] [CharP C p] [Algebra C B] [Algebra.Etale C B],
    Function.Bijective (PrimeSpectrum.comap (algebraMap C B)) →
      (∀ b : B, b ^ p ∈ (algebraMap C B).range) → Function.Bijective (algebraMap C B)

def FormallyEtaleOfFormallyEtaleModNilpotent : Prop :=
  ∀ (k : Type u) (A : Type v) (B : Type w) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] (I : Ideal k), IsNilpotent I → Module.Flat k A → Module.Flat k B →
    Algebra.FormallyEtale (A ⧸ I.map (algebraMap k A)) (B ⧸ (I.map (algebraMap k A)).map (algebraMap A B)) →
      Algebra.FormallyEtale A B

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
