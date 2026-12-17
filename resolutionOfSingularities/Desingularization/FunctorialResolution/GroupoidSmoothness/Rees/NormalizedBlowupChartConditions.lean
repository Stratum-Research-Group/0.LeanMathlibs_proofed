import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def NormalizedBlowupChartEmbedsReesChart : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A) (Q : BigradedData A K), IsReesData Q 𝔠 IS →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)),
      c ∈ 𝔠 → c' ∈ 𝔠 * IS →
      ∃ ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc',
        Function.Injective ρ ∧
        (∀ (k : ℕ) (x : K) (hx : x ∈ Q.piece (k, k)) (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')),
          (y : Localization.Away (algebraMap A K (c * c'))) =
              algebraMap K _ x * IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ k →
            ρ y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
              IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k) ∧
        ∀ z : Q.Chart hc hc', (∃ (k : ℕ) (x : K) (hx : x ∈ Q.piece (k, k)),
            z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k) ↔
          z ∈ Set.range ρ

def NormalizedBlowupChartSmoothBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing B]
    [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] (φK : K →+* KB),
    φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) →
    ∀ (𝔟 : Ideal A) (c : A),
      ∃ Φ : TensorProduct A B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 c) ≃ₐ[B]
          _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := KB) (𝔟.map (algebraMap A B)) (algebraMap A B c),
        ∀ (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 c) (b : B) (x : K) (n : ℕ),
          (y : Localization.Away (algebraMap A K c)) =
            algebraMap K _ x * IsLocalization.Away.invSelf (algebraMap A K c) ^ n →
          ((Φ (b ⊗ₜ y) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := KB) _ _) : Localization.Away (algebraMap B KB (algebraMap A B c))) =
            algebraMap KB _ (algebraMap B KB b * φK x) *
              IsLocalization.Away.invSelf (algebraMap B KB (algebraMap A B c)) ^ n

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
