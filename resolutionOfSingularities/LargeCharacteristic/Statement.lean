import LargeCharacteristic.Basic

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

def ResolutionHypotheses (d : ℕ) {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsReduced X ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧
    topologicalKrullDim X ≤ (d : WithBot ℕ∞)

def ResolutionConclusion {X W : Scheme.{u}} (J : X.IdealSheafData) (π : W ⟶ X) (U : X.Opens) :
    Prop :=
  IsBlowUp J π ∧
  (J.support : Set X) ⊆ singularLocus X ∧
  IsRegularScheme W ∧
  IsProper π ∧
  Dense (U : Set X) ∧
  IsIso (π ∣_ U) ∧
  (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧
  ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
      ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
      ∀ (w' : W) (h : w' ⤳ w),
        (w' ∈ π ⁻¹ᵁ U ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))

def ResolutionFieldsCharDimAtMost (p d : ℕ) : Prop :=
  p.Prime →
    ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          ResolutionConclusion J π U

def ResolutionAllFieldsLargeCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p → ResolutionFieldsCharDimAtMost.{u} p d

end LargeCharacteristic
