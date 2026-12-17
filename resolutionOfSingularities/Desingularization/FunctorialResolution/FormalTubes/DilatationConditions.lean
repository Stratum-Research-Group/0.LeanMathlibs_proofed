import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.Dilatation
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open KaehlerDifferential TensorProduct

def EtaleOfDifferentialBasis : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (r : ℕ) (x : Fin r → S),
    Algebra.Smooth R S → (∃ b : Module.Basis (Fin r) S Ω[S⁄R], ∀ i, b i = D R S (x i)) →
    letI := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin r) R) S

def ExistsAdaptedCoordinatesAtPoint : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (t : R) (W : Ideal A) (n : ℕ)
    (hW : Ideal.span {t ^ n} ≤ W.comap (algebraMap R A)),
    Algebra.Smooth R A →
    (letI := Ideal.Quotient.algebraQuotientOfLEComap hW
     Algebra.Smooth (R ⧸ Ideal.span {t ^ n}) (A ⧸ W)) →
    ∀ (q : Ideal A) [q.IsPrime], W ≤ q →
    ∃ (r s : ℕ) (x : Fin r → A), (∀ i : Fin r, i.val < s → x i ∈ W) ∧
      LinearIndependent q.ResidueField (fun i ↦ (1 : q.ResidueField) ⊗ₜ[A] D R A (x i)) ∧
      Submodule.span q.ResidueField (Set.range fun i ↦ (1 : q.ResidueField) ⊗ₜ[A] D R A (x i)) = ⊤ ∧
      ∀ w ∈ W, ∃ b ∉ q,
        b * w ∈ Ideal.span (x '' {i : Fin r | i.val < s}) ⊔ Ideal.span {algebraMap R A t ^ n} ⊔ q * W

def ExistsAdaptedCoordinatesNearPoint : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (t : R) (W : Ideal A) (n : ℕ)
    (hW : Ideal.span {t ^ n} ≤ W.comap (algebraMap R A)),
    Algebra.Smooth R A →
    (letI := Ideal.Quotient.algebraQuotientOfLEComap hW
     Algebra.Smooth (R ⧸ Ideal.span {t ^ n}) (A ⧸ W)) →
    ∀ (q : Ideal A) [q.IsPrime], W ≤ q →
    ∃ g : A, g ∉ q ∧ ∃ (r s : ℕ) (x : Fin r → A), (∀ i : Fin r, i.val < s → x i ∈ W) ∧
      W.map (algebraMap A (Localization.Away g)) =
        (Ideal.span (x '' {i : Fin r | i.val < s}) ⊔ Ideal.span {algebraMap R A t ^ n}).map
          (algebraMap A (Localization.Away g)) ∧
      ∃ b : Module.Basis (Fin r) (Localization.Away g) Ω[Localization.Away g⁄R],
        ∀ i, b i = D R (Localization.Away g) (algebraMap A _ (x i))

def DilatationFinitePresentation : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (T : A) (W : Ideal A) (n : ℕ),
    IsNoetherianRing R → Algebra.FiniteType R A → Algebra.FinitePresentation R (dilatation T W n)

def DilatationCommutesWithLocalization : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (T : A) (W : Ideal A) (n : ℕ) (g : A),
    Nonempty (Localization.Away (algebraMap A (dilatation T W n) g) ≃ₐ[R]
      dilatation (algebraMap A (Localization.Away g) T) (W.map (algebraMap A (Localization.Away g))) n)

def DilatationOfUnitIdeal : Prop :=
  ∀ (A : Type u) [CommRing A] (T : A) (n : ℕ), 0 < n → dilatation T (⊤ : Ideal A) n = ⊤

def SmoothDilatationOfEtaleCoordinates : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (t : R) (n r s : ℕ) (x : Fin r → A),
    t ∈ nonZeroDivisors R →
    (letI := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
     Algebra.Etale (MvPolynomial (Fin r) R) A) →
    Algebra.Smooth R (dilatation (algebraMap R A t)
      (Ideal.span (x '' {i : Fin r | i.val < s}) ⊔ Ideal.span {algebraMap R A t ^ n}) n)

end Desingularization.FunctorialResolution.FormalTubes
