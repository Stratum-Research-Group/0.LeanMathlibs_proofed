import Mathlib

universe u v w x y

namespace Foliation.Algebra

def DerivationExtendsUniquelyAlgebraic : Prop :=
  ∀ (R : Type u) (F : Type v) (F' : Type w) (M : Type x)
    [CommRing R] [Field F] [Field F'] [CharZero F]
    [Algebra R F] [Algebra R F'] [Algebra F F'] [IsScalarTower R F F'] [Algebra.IsAlgebraic F F']
    [AddCommGroup M] [Module F' M] [Module F M] [IsScalarTower F F' M]
    [Module R M] [IsScalarTower R F' M],
    ∀ D : Derivation R F M, ∃! D' : Derivation R F' M, D'.compAlgebraMap F = D

def DerivationEqOfEqOnTranscendenceBasis : Prop :=
  ∀ (R : Type u) (F : Type v) (F' : Type w) (M : Type x) (ι : Type y)
    [CommRing R] [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra R F']
    [AddCommGroup M] [Module F' M] [Module R M]
    (b : ι → F'), IsTranscendenceBasis F b →
    ∀ D₁ D₂ : Derivation R F' M,
      (∀ c : F, D₁ (algebraMap F F' c) = D₂ (algebraMap F F' c)) →
      (∀ i, D₁ (b i) = D₂ (b i)) → D₁ = D₂

def AlgebraicIndependentOfKaehlerLinearIndependent : Prop :=
  ∀ (F : Type v) (F' : Type w) (ι : Type y) [Field F] [Field F'] [CharZero F] [Algebra F F']
    (a : ι → F'),
    LinearIndependent F' (fun i => KaehlerDifferential.D F F' (a i)) → AlgebraicIndependent F a

def DerivationAlgebraicExtensionFacts : Prop :=
  DerivationExtendsUniquelyAlgebraic.{u, v, w, x} ∧ DerivationEqOfEqOnTranscendenceBasis.{u, v, w, x, y} ∧
    AlgebraicIndependentOfKaehlerLinearIndependent.{v, w, y}

example (K : Type) [Field K] : Algebra.IsAlgebraic K (AlgebraicClosure K) := inferInstance
example (K : Type) [Field K] :
    IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure K) := inferInstance
example : CharZero ℚ := inferInstance

end Foliation.Algebra
