import Mathlib

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

noncomputable def inverseImageIdeal {T X : Scheme.{u}} (J : X.IdealSheafData) (g : T ⟶ X) :
    T.IdealSheafData :=
  J.comap g

def IsEffectiveCartier {T : Scheme.{u}} (I : T.IdealSheafData) : Prop :=
  ∀ x : T, ∃ V : T.affineOpens, x ∈ (V : T.Opens) ∧
    ∃ g : Γ(T, V), I.ideal V = Ideal.span {g} ∧ g ∈ nonZeroDivisors Γ(T, V)

def IsBlowUp {X W : Scheme.{u}} (J : X.IdealSheafData) (π : W ⟶ X) : Prop :=
  IsEffectiveCartier (inverseImageIdeal J π) ∧
    ∀ (T : Scheme.{u}) (g : T ⟶ X), IsEffectiveCartier (inverseImageIdeal J g) →
      ∃! h : T ⟶ W, h ≫ π = g

def IsRegularScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def singularLocus (X : Scheme.{u}) : Set X :=
  {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

theorem mem_singularLocus_iff {X : Scheme.{u}} (x : X) :
    x ∈ singularLocus X ↔ ¬ IsRegularLocalRing (X.presheaf.stalk x) :=
  Iff.rfl

theorem isRegularScheme_iff_singularLocus_eq_empty (X : Scheme.{u}) :
    IsRegularScheme X ↔ singularLocus X = ∅ := by
  simp only [IsRegularScheme, singularLocus, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
    not_not]

end LargeCharacteristic
