import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverInt
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open IsLocalRing

abbrev IntMvPolynomial (N : ℕ) := MvPolynomial (Fin N) ℤ

def IsCotangentLinearIndependent {N c : ℕ} (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime] : Prop :=
  ∃ h : ∀ j, algebraMap (IntMvPolynomial N) (Localization.AtPrime z) (F j) ∈ maximalIdeal (Localization.AtPrime z),
    LinearIndependent (ResidueField (Localization.AtPrime z))
      (fun j => (maximalIdeal (Localization.AtPrime z)).toCotangent ⟨_, h j⟩)

def RegularQuotientIffCotangentIndependent : Prop :=
  ∀ (B : Type) [CommRing B] [IsRegularLocalRing B] (I : Ideal B), I ≤ maximalIdeal B →
    (IsRegularLocalRing (B ⧸ I) ↔
      ∃ (c : ℕ) (F : Fin c → B) (h : ∀ j, F j ∈ maximalIdeal B),
        I = Ideal.span (Set.range F) ∧
        LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨F j, h j⟩))

def HasJacobianMinorNotMem {N c : ℕ} (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) : Prop :=
  ∃ s : Fin c ↪ Fin N, Matrix.det (Matrix.of fun j k => MvPolynomial.pderiv (s k) (F j)) ∉ z

def CotangentIndependentIffJacobianMinorCharZero : Prop :=
  ∀ (N c : ℕ) (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime], (∀ j, F j ∈ z) →
    (∀ n : ℤ, n ≠ 0 → (algebraMap ℤ (IntMvPolynomial N) n) ∉ z) → (IsCotangentLinearIndependent F z ↔ HasJacobianMinorNotMem F z)

def HasPDerivationMinorNotMem (p : ℕ) {N c : ℕ} (F G : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) : Prop :=
  ∃ s : Fin c ↪ Fin (N + 1), Matrix.det (Matrix.of fun j k =>
    Fin.cases (G j) (fun i => MvPolynomial.pderiv i (F j) ^ p) (s k)) ∉ z

def CotangentIndependentIffPDerivationMinorCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N c : ℕ) (F G : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime],
    (∀ j, F j ∈ z) → (∀ j, (p : IntMvPolynomial N) * G j = MvPolynomial.expand p (F j) - F j ^ p) →
    (p : IntMvPolynomial N) ∈ z → (IsCotangentLinearIndependent F z ↔ HasPDerivationMinorNotMem p F G z)

def CotangentIndependentLocusOpen : Prop :=
  ∀ (N c : ℕ) (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime], (∀ j, F j ∈ z) → IsCotangentLinearIndependent F z →
    ∃ s ∉ z, ∀ (z' : Ideal (IntMvPolynomial N)) [z'.IsPrime], (∀ j, F j ∈ z') → s ∉ z' → IsCotangentLinearIndependent F z'

def PDerivationMinorsVanishOfSpecialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N c : ℕ) (F G : Fin c → IntMvPolynomial N) (u z : Ideal (IntMvPolynomial N)) [u.IsPrime] [z.IsPrime],
    (∀ j, F j ∈ u) → u ≤ z → (p : IntMvPolynomial N) ∉ u → (p : IntMvPolynomial N) ∈ z →
    (∀ j, (p : IntMvPolynomial N) * G j = MvPolynomial.expand p (F j) - F j ^ p) →
    ¬ HasJacobianMinorNotMem F u → ¬ HasPDerivationMinorNotMem p F G z

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
