import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis
import Foliation.Compat.Blowups.StrictTransform
namespace Foliation.Statement.SchemeDerivation end Foliation.Statement.SchemeDerivation

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement

section

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

noncomputable def _root_.Foliation.Statement.SchemeDerivation.add (θ₁ θ₂ : SchemeDerivation k X p) : SchemeDerivation k X p where
  der U a := θ₁.der U a + θ₂.der U a
  isDerivation U := by
    letI := Hironaka.sectionsAlgebra k p U.1
    obtain ⟨D₁, h₁⟩ := θ₁.isDerivation U
    obtain ⟨D₂, h₂⟩ := θ₂.isDerivation U
    refine ⟨D₁ + D₂, ?_⟩
    funext a
    simp only [Derivation.coe_add, Pi.add_apply]
    rw [← h₁, ← h₂]
  map_restrict U V h a := by
    rw [map_add, θ₁.map_restrict, θ₂.map_restrict]

noncomputable def _root_.Foliation.Statement.SchemeDerivation.sub (θ₁ θ₂ : SchemeDerivation k X p) : SchemeDerivation k X p where
  der U a := θ₁.der U a - θ₂.der U a
  isDerivation U := by
    letI := Hironaka.sectionsAlgebra k p U.1
    obtain ⟨D₁, h₁⟩ := θ₁.isDerivation U
    obtain ⟨D₂, h₂⟩ := θ₂.isDerivation U
    refine ⟨D₁ - D₂, ?_⟩
    funext a
    simp only [Derivation.coe_sub, Pi.sub_apply]
    rw [← h₁, ← h₂]
  map_restrict U V h a := by
    rw [map_sub, θ₁.map_restrict, θ₂.map_restrict]

end

def DerivationLiftAddSub : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (θ₁ θ₂ : SchemeDerivation k X p)
    (η₁ η₂ : SchemeDerivation k Y q), η₁.IsLift f θ₁ → η₂.IsLift f θ₂ →
      (SchemeDerivation.add η₁ η₂).IsLift f (SchemeDerivation.add θ₁ θ₂) ∧ (SchemeDerivation.sub η₁ η₂).IsLift f (SchemeDerivation.sub θ₁ θ₂)

def ExistsUniqueInducedOnSubscheme : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) (I : X.IdealSheafData), θ.Preserves I →
      ∃! θbar : SchemeDerivation k I.subscheme (I.subschemeι ≫ p), θbar.IsLift I.subschemeι θ

def PreservesMarkedImageIdeal : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) (I : X.IdealSheafData)
    (θbar : SchemeDerivation k I.subscheme (I.subschemeι ≫ p)) (Jbar : I.subscheme.IdealSheafData),
    θbar.IsLift I.subschemeι θ → θ.Preserves I → θbar.Preserves Jbar →
      θ.Preserves (Desingularization.Blowup.schemeImageIdeal I.subschemeι Jbar)

def ExistsUniqueLiftLocalIso : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
    (∀ y : Y, ∃ V : Y.Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ f)) →
    ∀ θ : SchemeDerivation k X p, ∃! θY : SchemeDerivation k Y (f ≫ p), θY.IsLift f θ

def PreservesIffComapOfSurjectiveLocalIso : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X), Function.Surjective f.base →
    (∀ y : Y, ∃ V : Y.Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ f)) →
    ∀ (θ : SchemeDerivation k X p) (θY : SchemeDerivation k Y q), θY.IsLift f θ →
      ∀ I : X.IdealSheafData, θ.Preserves I ↔ θY.Preserves (I.comap f)

def ExistsUniqueCoprodDerivation : Prop :=
  ∀ (k : Type u) [Field k] (X₁ X₂ : Scheme.{u}) (p : (X₁ ⨿ X₂) ⟶ Spec (CommRingCat.of k))
    (θ₁ : SchemeDerivation k X₁ (coprod.inl ≫ p)) (θ₂ : SchemeDerivation k X₂ (coprod.inr ≫ p)),
    ∃! Θ : SchemeDerivation k (X₁ ⨿ X₂) p, θ₁.IsLift coprod.inl Θ ∧ θ₂.IsLift coprod.inr Θ

end Foliation.EquivariantResolution
