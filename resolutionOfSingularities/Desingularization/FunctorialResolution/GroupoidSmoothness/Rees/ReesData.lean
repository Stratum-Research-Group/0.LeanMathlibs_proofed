import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def IsIntegralOverIdeal (I : Ideal A) (x : K) : Prop :=
  ∃ (n : ℕ) (a : ℕ → A), (∀ i, a i ∈ I ^ i) ∧
    x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * x ^ (n - i) = 0

def IsReesData (Q : BigradedData A K) (𝔠 IS : Ideal A) : Prop :=
  Q.baseIdeal = IS ∧ ∀ ν : ℕ × ℕ, (Q.piece ν : Set K) = {x | IsIntegralOverIdeal (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2) x}

def ReesDataExists : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔠 IS : Ideal A), ∃ Q : BigradedData A K, IsReesData Q 𝔠 IS

abbrev _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.Chart (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Type u :=
  Localization.Away (Q.generator h₁ * Q.generator h₂)

noncomputable def _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Q.Chart h₁ h₂ :=
  algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
    IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)

def ReesFiniteType : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A)
    (Q : BigradedData A K), IsReesData Q 𝔠 IS → Q.bigradedAlgebra.FG

def ReesNormality : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A)
    (Q : BigradedData A K), IsReesData Q 𝔠 IS →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
      (P : Ideal (Q.Chart h₁ h₂)) [P.IsPrime],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)

def ChartParameterRegular : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (𝔞 IS : Ideal A) (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ Q : BigradedData A K, IsReesData Q (𝔞 ^ a * IS ^ b) IS →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Q.chartParameter h₁ h₂ ∈ nonZeroDivisors (Q.Chart h₁ h₂) ∧
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS = Ideal.span {Q.chartParameter h₁ h₂}

def ReesCommutesWithBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing B]
    [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] (φK : K →+* KB),
    φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) →
    ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (QB : BigradedData B KB), IsReesData Q 𝔠 IS →
      IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)) →
      ∃ Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra,
        ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
          ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
            AddMonoidAlgebra.single ν (algebraMap B KB b * φK x)

noncomputable def normalizedBlowupChart (𝔞 : Ideal A) (f : A) : Subalgebra A (Localization.Away (algebraMap A K f)) :=
  (integralClosure (Algebra.adjoin A {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf
    (algebraMap A K f)}) (Localization.Away (algebraMap A K f))).restrictScalars A

def ReesSmoothAwayFromParameter : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (𝔞 IS : Ideal A) (a b : ℕ),
    1 ≤ a → 1 ≤ b →
    (∀ f ∈ 𝔞, ∀ g ∈ IS,
      letI : Algebra k (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) g)) :=
        ((algebraMap A _).comp (algebraMap k A)).toAlgebra
      Algebra.Smooth k (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) g))) →
    ∀ Q : BigradedData A K, IsReesData Q (𝔞 ^ a * IS ^ b) IS →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI : Algebra (Polynomial k) (Localization.Away (Q.chartParameter h₁ h₂)) :=
        ((Polynomial.aeval (algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) (Q.chartParameter h₁ h₂))).toRingHom).toAlgebra
      Algebra.Smooth (Polynomial k) (Localization.Away (Q.chartParameter h₁ h₂))

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
