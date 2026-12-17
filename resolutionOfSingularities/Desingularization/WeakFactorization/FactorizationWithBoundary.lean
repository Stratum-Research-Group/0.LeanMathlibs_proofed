import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.WeakFactorization
open Desingularization.SingleBlowup.BlowupResolutions

def IsSncCompatible (W : Scheme.{u}) (V : W.Opens) (C : W.IdealSheafData) : Prop :=
  ∀ w ∈ (C.support : Set W), ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w)
    (S T : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (W.presheaf.stalk w) = m ∧
    (∀ (w' : W) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))) ∧
    ∃ (U : W.affineOpens) (hw : w ∈ (U : W.Opens)),
      Ideal.map (W.presheaf.germ (U : W.Opens) w hw).hom (C.ideal U) = Ideal.span (z '' (T : Set (Fin m)))

def IsPermissibleBlowup {V' W : Scheme.{u}} (π : V' ⟶ W) (B : Set W) (V : W.Opens) : Prop :=
  ∃ C : W.IdealSheafData, IsRegularScheme C.subscheme ∧ (C.support : Set W) ⊆ B ∧ IsSncCompatible W V C ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π C

def IsFactorizationStepWithBoundary {Y W W' : Scheme.{u}} (g : W ⟶ Y) (g' : W' ⟶ Y) (B : Set Y) (V₂ : Y.Opens) : Prop :=
  (∃ π : W' ⟶ W, π ≫ g = g' ∧ IsPermissibleBlowup π (g.base ⁻¹' B) (g ⁻¹ᵁ V₂)) ∨
  (∃ π : W ⟶ W', π ≫ g' = g ∧ IsPermissibleBlowup π (g'.base ⁻¹' B) (g' ⁻¹ᵁ V₂))

def HasWeakFactorizationWithBoundary {X Y : Scheme.{u}} (φ : X ⟶ Y) (B : Set Y) (V₂ : Y.Opens) : Prop :=
  ∃ (l : ℕ) (V : Fin (l + 1) → Scheme.{u}) (g : ∀ i, V i ⟶ Y),
    (∀ i, IsIntegral (V i) ∧ IsRegularScheme (V i) ∧ Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement (V i) ((g i) ⁻¹ᵁ V₂) ∧
      ∃ J : Y.IdealSheafData, (J.support : Set Y) ⊆ B ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (g i) J) ∧
    (∃ e : V 0 ≅ X, e.hom ≫ φ = g 0) ∧ IsIso (g (Fin.last l)) ∧
    ∀ i : Fin l, IsFactorizationStepWithBoundary (g i.castSucc) (g i.succ) B V₂

def WeakFactorizationWithBoundary : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f], IsRegularScheme Y →
    ∀ (V₂ : Y.Opens), Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V₂ →
    ∀ (I : Y.IdealSheafData) (X : Scheme.{u}) (φ : X ⟶ Y), I ≠ ⊥ →
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong φ I → IsRegularScheme X → Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement X (φ ⁻¹ᵁ V₂) →
      HasWeakFactorizationWithBoundary φ ((I.support : Set Y) ∪ (V₂ : Set Y)ᶜ) V₂

def WeakFactorizationWithBoundaryOfToric : Prop := ToricWeakFactorization → WeakFactorizationWithBoundary.{u}

end Desingularization.WeakFactorization
