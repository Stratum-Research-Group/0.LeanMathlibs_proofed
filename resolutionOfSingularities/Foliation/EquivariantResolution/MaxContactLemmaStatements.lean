import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis
import ResolutionCharZero.Blowup
import ResolutionCharZero.Derivations.BlowupDerivEstimate

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

def ExistsUniqueRelativeLiftAlongBlowup : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X)
    (I : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf π I →
    ∀ (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) (δ : Γ(X, U.1) → Γ(X', V.1)),
      (∀ a b, δ (a + b) = δ a + δ b) →
      (∀ a b, δ (a * b) = (π.appLE U.1 V.1 h).hom a * δ b + (π.appLE U.1 V.1 h).hom b * δ a) →
      (∀ c : k, δ (Hironaka.sectionsAlgebraMap k p U.1 c) = 0) →
      (∀ a ∈ I.ideal U, δ a ∈ (I.comap π).ideal V) →
      ∃! D : Γ(X', V.1) → Γ(X', V.1),
        (letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
          ∃ D' : Derivation k Γ(X', V.1) Γ(X', V.1), ⇑D' = D) ∧
        ∀ a, D ((π.appLE U.1 V.1 h).hom a) = δ a

def LocallyInIdealDerivations {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    (η : SchemeDerivation k X p) (N : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ (n : ℕ) (a : Fin n → Γ(X, U.1)) (d : Fin n → Γ(X, U.1) → Γ(X, U.1)),
      (∀ l, a l ∈ N.ideal U) ∧
      (∀ l, letI := Hironaka.sectionsAlgebra k p U.1
        ∃ D : Derivation k Γ(X, U.1) Γ(X, U.1), ⇑D = d l) ∧
      ∀ s, η.der U s = ∑ l, a l * d l s

def MaxContactPassesToControlledTransform : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hZ : Hironaka.HasSNCWith p Z E) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z)
    (W : X.IdealSheafData) (μ : ℕ) (hW : W ≤ Z ^ μ), 1 ≤ μ →
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := Hironaka.smooth_comp_of_isBlowup hZ hπ
    ∀ η : SchemeDerivation k X p, LocallyInIdealDerivations η (Hironaka.derivIdealSheafIter k p (μ - 1) W) →
      η.Preserves Z ∧
      (∃ η' : SchemeDerivation k X₁ (π ≫ p), η'.IsLift π η) ∧
      ∀ η' : SchemeDerivation k X₁ (π ≫ p), η'.IsLift π η →
        LocallyInIdealDerivations η' (Hironaka.derivIdealSheafIter k (π ≫ p) (μ - 1)
          (Hironaka.controlledTransform π Z W μ hπ hW))

def MaxContactPassesToDivisorQuotient : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (Z W' : X.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ η : SchemeDerivation k X p, LocallyInIdealDerivations η (Hironaka.derivIdealSheafIter k p (μ - 1) (Z ^ μ * W')) →
      η.Preserves Z ∧ LocallyInIdealDerivations η (Hironaka.derivIdealSheafIter k p (μ - 1) W')

end Foliation.EquivariantResolution
