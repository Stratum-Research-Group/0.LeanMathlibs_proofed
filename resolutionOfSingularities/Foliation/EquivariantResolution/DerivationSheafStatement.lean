import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

def ExistsUniqueDerGlueOfAffineBasis : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (B : X.affineOpens → Prop)
    (_hB : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 → ∃ W : X.affineOpens, B W ∧ x ∈ W.1 ∧ W.1 ≤ V.1)
    (δ : ∀ W : X.affineOpens, B W → Γ(X, W.1) → Γ(X, W.1))
    (_hδ : ∀ (W : X.affineOpens) (hW : B W),
      letI := Hironaka.sectionsAlgebra k p W.1
      ∃ D : Derivation k Γ(X, W.1) Γ(X, W.1), ⇑D = δ W hW)
    (_hc : ∀ (W₁ W₂ : X.affineOpens) (h₁ : B W₁) (h₂ : B W₂) (h : W₂.1 ≤ W₁.1) (a : Γ(X, W₁.1)),
      δ W₂ h₂ ((X.presheaf.map (homOfLE h).op).hom a) =
        (X.presheaf.map (homOfLE h).op).hom (δ W₁ h₁ a)),
    ∃! θ : SchemeDerivation k X p, ∀ (W : X.affineOpens) (hW : B W), θ.der W = δ W hW

def ExistsUniqueDerExtOfAffine : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsAffine X] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Γ(X, ⊤) → Γ(X, ⊤))
    (_hD : letI := Hironaka.sectionsAlgebra k p ⊤
      ∃ D' : Derivation k Γ(X, ⊤) Γ(X, ⊤), ⇑D' = D),
    ∃! θ : SchemeDerivation k X p, θ.der ⟨⊤, isAffineOpen_top X⟩ = D

def ExistsUniqueLiftOpenImmersion : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X)
    [IsOpenImmersion f] (θ : SchemeDerivation k X p),
    ∃! θY : SchemeDerivation k Y (f ≫ p), θY.IsLift f θ

def DerivationLiftComp : Prop :=
  ∀ (k : Type u) [Field k] (X Y Z : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (r : Z ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (g : Z ⟶ Y)
    (θX : SchemeDerivation k X p) (θY : SchemeDerivation k Y q) (θZ : SchemeDerivation k Z r),
    θY.IsLift f θX → θZ.IsLift g θY → θZ.IsLift (g ≫ f) θX

def PreservesIffOpenCover : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) (I : X.IdealSheafData) (ι : Type u) (U : ι → X.Opens)
    (_hU : ⨆ i, U i = ⊤) (θU : ∀ i, SchemeDerivation k (U i).toScheme ((U i).ι ≫ p)),
    (∀ i, (θU i).IsLift (U i).ι θ) →
      (θ.Preserves I ↔ ∀ i, (θU i).Preserves (I.comap (U i).ι))

def PreservesComapOfLift : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (θX : SchemeDerivation k X p)
    (θY : SchemeDerivation k Y q) (I : X.IdealSheafData),
    θY.IsLift f θX → θX.Preserves I → θY.Preserves (I.comap f)

end Foliation.EquivariantResolution
