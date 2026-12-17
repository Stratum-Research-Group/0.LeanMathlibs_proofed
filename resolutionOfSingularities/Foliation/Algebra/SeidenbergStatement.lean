import Mathlib

universe u v w

def Foliation.Algebra.DerivationPreservesIntegralClosure : Prop :=
  ∀ (R : Type w) (A : Type u) (K : Type v) [CommRing R] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra ℚ A] [Field K] [Algebra R K] [Algebra A K] [IsFractionRing A K]
    (D : Derivation R K K),
    (∀ a : A, D (algebraMap A K a) ∈ (algebraMap A K).range) →
    ∀ x ∈ integralClosure A K, D x ∈ integralClosure A K

def Foliation.Algebra.DerivationExtendsToIntegralClosure : Prop :=
  ∀ (R : Type w) (A : Type u) (K : Type v) [CommRing R] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra ℚ A] [Field K] [Algebra R A] [Algebra A K] [Algebra R K]
    [IsScalarTower R A K] [IsFractionRing A K] (D : Derivation R A A),
    ∃! D' : Derivation R (integralClosure A K) (integralClosure A K),
      ∀ a : A, D' (algebraMap A (integralClosure A K) a) =
        algebraMap A (integralClosure A K) (D a)

def Foliation.Algebra.SeidenbergDerivationIntegralClosure : Prop := DerivationPreservesIntegralClosure.{u, v, w} ∧ DerivationExtendsToIntegralClosure.{u, v, w}

example : ∃ (D : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)), D Polynomial.X = 1 ∧
    IsNoetherianRing (Polynomial ℚ) ∧ IsFractionRing (Polynomial ℚ) (FractionRing (Polynomial ℚ)) :=
  ⟨Polynomial.derivative', by simp, inferInstance, inferInstance⟩
