import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

def IsRestriction {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (e : K)
    (Qe : BigradedData A (Localization.Away e)) : Prop :=
  Qe.baseIdeal = Q.baseIdeal ∧ ∀ ν, (Qe.piece ν : Set (Localization.Away e)) = algebraMap K (Localization.Away e) '' (Q.piece ν : Set K)

def RestrictionExists : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔠 IS : Ideal A) (Q : BigradedData A K), IsReesData Q 𝔠 IS →
    ∀ e ∈ Q.piece 0, IsIdempotentElem e → ∃ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe ∧ IsReesData Qe 𝔠 IS

def HasRelativeDimension (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) (D : ℕ) : Prop :=
  ∀ (n₁ n₁' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n₁' + 1)),
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
    ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
        P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D

def NormalizedBlowupSmoothAway (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (𝔞 IS : Ideal A) : Prop :=
  ∀ f ∈ 𝔞, ∀ g ∈ IS,
    letI : Algebra k (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) g)) :=
      ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    Algebra.Smooth k (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) g))

def RelativeDimensionDecomposition : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (𝔞 IS : Ideal A) (a b : ℕ),
    1 ≤ a → 1 ≤ b → NormalizedBlowupSmoothAway k (K := K) 𝔞 IS →
    ∀ Q : BigradedData A K, IsReesData Q (𝔞 ^ a * IS ^ b) IS →
    ∃ (s : Finset ℕ) (e : ℕ → K), (∀ D ∈ s, e D ∈ Q.piece 0 ∧ IsIdempotentElem (e D)) ∧
      (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → e D * e D' = 0) ∧ ∑ D ∈ s, e D = 1 ∧
      ∀ D ∈ s, ∀ Qe : BigradedData A (Localization.Away (e D)), IsRestriction Q (e D) Qe → HasRelativeDimension k Qe D

def RelativeDimensionUnique : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (𝔞 IS : Ideal A) (a b : ℕ),
    1 ≤ a → 1 ≤ b → NormalizedBlowupSmoothAway k (K := K) 𝔞 IS →
    (∃ f ∈ 𝔞, f ∈ nonZeroDivisors A) → (∃ g ∈ IS, g ∈ nonZeroDivisors A) →
    ∀ Q : BigradedData A K, IsReesData Q (𝔞 ^ a * IS ^ b) IS →
    ∀ (s : Finset ℕ) (e : ℕ → K), (∀ D ∈ s, e D ∈ Q.piece 0 ∧ IsIdempotentElem (e D)) →
      (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → e D * e D' = 0) → ∑ D ∈ s, e D = 1 →
      (∀ D ∈ s, ∀ Qe : BigradedData A (Localization.Away (e D)), IsRestriction Q (e D) Qe → HasRelativeDimension k Qe D) →
    ∀ (D : ℕ) (f : K), f ∈ Q.piece 0 → IsIdempotentElem f → f ≠ 0 →
      (∀ Qf : BigradedData A (Localization.Away f), IsRestriction Q f Qf → HasRelativeDimension k Qf D) → f * e D = f ∧ D ∈ s

def RelativeDimensionCanonical : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K]
    [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] [Algebra.FiniteType k B]
    [IsReduced B] [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] (l : ℕ),
    Module.Free B (KaehlerDifferential A B) → Module.finrank B (KaehlerDifferential A B) = l →
    ∀ (φK : K →+* KB), φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) →
    ∀ (𝔞 IS : Ideal A) (a b : ℕ), 1 ≤ a → 1 ≤ b → NormalizedBlowupSmoothAway k (K := K) 𝔞 IS →
    ∀ (Q : BigradedData A K) (QB : BigradedData B KB), IsReesData Q (𝔞 ^ a * IS ^ b) IS →
      IsReesData QB ((𝔞.map (algebraMap A B)) ^ a * (IS.map (algebraMap A B)) ^ b) (IS.map (algebraMap A B)) →
    ∀ (D : ℕ) (e : K), e ∈ Q.piece 0 → IsIdempotentElem e →
      (∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe D) →
      φK e ≠ 0 → ∀ QBe : BigradedData B (Localization.Away (φK e)), IsRestriction QB (φK e) QBe → HasRelativeDimension k QBe (D + l)

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
