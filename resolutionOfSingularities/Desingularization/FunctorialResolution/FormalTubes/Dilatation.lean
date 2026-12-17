import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

noncomputable def dilatation {A : Type u} [CommRing A] (T : A) (W : Ideal A) (n : ℕ) : Subalgebra A (Localization.Away T) :=
  Algebra.adjoin A {x | ∃ w ∈ W, x = algebraMap A _ w * IsLocalization.Away.invSelf T ^ n}

def DilatationUniversalProperty : Prop :=
  ∀ (A Q : Type u) [CommRing A] [CommRing Q] (T : A) (W : Ideal A) (n : ℕ) (u : A →+* Q),
    u T ∈ nonZeroDivisors Q →
    ((∃ v : dilatation T W n →+* Q, v.comp (algebraMap A _) = u) ↔ ∀ w ∈ W, u w ∈ Ideal.span {u T ^ n}) ∧
    ∀ v v' : dilatation T W n →+* Q, v.comp (algebraMap A _) = u → v'.comp (algebraMap A _) = u → v = v'

def DilatationFlatBaseChange : Prop :=
  ∀ (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A'] (T : A) (W : Ideal A) (n : ℕ), Module.Flat A A' →
    Nonempty (TensorProduct A A' (dilatation T W n) ≃ₐ[A'] dilatation (algebraMap A A' T) (W.map (algebraMap A A')) n)

def DilatationSmooth : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] (T : A) (W : Ideal A) (n : ℕ),
    letI := polynomialAlgebraOf (k := k) T
    ∀ hW : Ideal.span {(Polynomial.X : Polynomial k) ^ n} ≤ W.comap (algebraMap (Polynomial k) A),
    Algebra.Smooth (Polynomial k) A →
    (letI := Ideal.Quotient.algebraQuotientOfLEComap hW
     Algebra.Smooth (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ n}) (A ⧸ W)) →
    Algebra.Smooth (Polynomial k) (dilatation T W n)

def SmoothLiftingModPow : Prop :=
  ∀ (R₀ S R : Type u) [CommRing R₀] [CommRing S] [CommRing R] [Algebra R₀ S] [Algebra R₀ R] (t : R),
    Algebra.Smooth R₀ S → IsAdicCompleteNonZeroDivisor R t → ∀ n : ℕ, 0 < n →
    ∀ f : S →ₐ[R₀] R ⧸ Ideal.span {t ^ n}, ∃ g : S →ₐ[R₀] R, (Ideal.Quotient.mkₐ R₀ _).comp g = f

end Desingularization.FunctorialResolution.FormalTubes
