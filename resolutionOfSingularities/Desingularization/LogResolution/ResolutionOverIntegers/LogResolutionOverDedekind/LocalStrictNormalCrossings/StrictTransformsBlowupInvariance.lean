import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace StrictTransformIso

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem base_base_inv_apply {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (b : B) :
    φ.base ((inv φ).base b) = b := by
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl

theorem vanishingIdeal_preimageCloseds {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (Z : TopologicalSpace.Closeds B) :
    Scheme.IdealSheafData.vanishingIdeal (preimageCloseds φ Z) = (Scheme.IdealSheafData.vanishingIdeal Z).comap φ := by
  apply le_antisymm
  · set J := Scheme.IdealSheafData.vanishingIdeal (preimageCloseds φ Z)
    have hJ : J = (J.comap (inv φ)).comap φ := by
      rw [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.comap_id]
    rw [hJ]
    apply Scheme.IdealSheafData.comap_mono
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal, Scheme.IdealSheafData.support_comap]
    intro z hz
    show (inv φ).base z ∈ (J.support : Set A)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    show φ.base ((inv φ).base z) ∈ (Z : Set B)
    rw [base_base_inv_apply]; exact hz
  · rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal, Scheme.IdealSheafData.support_comap]
    intro a ha
    show φ.base a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set B)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact ha

theorem isStrictNormalCrossingsFamilyAt_preimageCloseds {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] {q : ℕ}
    (L : Fin q → TopologicalSpace.Closeds B) (a : A) (h : IsStrictNormalCrossingsFamilyAt B L (φ.base a)) :
    IsStrictNormalCrossingsFamilyAt A (fun i => preimageCloseds φ (L i)) a := by
  obtain ⟨hreg, n, r, emb, hrsop, hid⟩ := h
  let e : B.presheaf.stalk (φ.base a) ≃+* A.presheaf.stalk a :=
    (asIso (φ.stalkMap a)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e, n, fun i => e (r i),
    ⟨fun i => emb ⟨i.1, i.2⟩, fun i j hij => Subtype.ext (congrArg Subtype.val (emb.injective hij))⟩, ⟨?_, ?_⟩, ?_⟩
  · have h1 : Ideal.map e (Ideal.span (Set.range r)) = Ideal.span (Set.range fun i => e (r i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hrsop.1, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [← ringKrullDim_eq_of_ringEquiv e]; exact hrsop.2
  · intro i
    rw [stalkIdeal_eq_hironakaStalkIdeal, vanishingIdeal_preimageCloseds, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap, ← stalkIdeal_eq_hironakaStalkIdeal,
      hid ⟨i.1, i.2⟩, Ideal.map_span, Set.image_singleton]
    rfl

theorem strictTransform_isIso_comp {W₁ W₂ Y : Scheme.{u}} (φ : W₂ ⟶ W₁) [IsIso φ] (c₁ : W₁ ⟶ Y) (Z D : Set Y) :
    strictTransform (φ ≫ c₁) Z D = preimageCloseds φ (strictTransform c₁ Z D) := by
  apply TopologicalSpace.Closeds.ext
  show closure ((φ ≫ c₁).base ⁻¹' (D \ Z)) = φ.base ⁻¹' closure (c₁.base ⁻¹' (D \ Z))
  have := (φ.homeomorph).preimage_closure (c₁.base ⁻¹' (D \ Z))
  rw [Scheme.Hom.comp_base]
  exact this.symm

end StrictTransformIso

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictTransformIso in
theorem normalCrossingsStrictTransformsBlowupInvariant : NormalCrossingsStrictTransformsBlowupInvariant.{u} := by
  intro Y K W₁ W₂ c₁ c₂ h₁ h₂ Z m D hC
  obtain ⟨q, V, hirr, hU, hL⟩ := hC
  obtain ⟨e, he⟩ := h₁.exists_iso h₂
  have hφ : e.inv ≫ c₁ = c₂ := by rw [← he, Iso.inv_hom_id_assoc]
  subst hφ
  refine ⟨q, fun j => preimageCloseds e.inv (V j), ?_, ?_, ?_⟩
  · intro j
    show IsIrreducible (e.inv.base ⁻¹' (V j : Set W₁))
    have hs : e.inv.base ⁻¹' (V j : Set W₁) = e.inv.homeomorph.symm '' (V j : Set W₁) := by
      rw [Homeomorph.image_symm]; rfl
    rw [hs]
    exact (hirr j).image _ e.inv.homeomorph.symm.continuous.continuousOn
  · show ⋃ j, e.inv.base ⁻¹' (V j : Set W₁) = e.inv.base ⁻¹' (c₁.base ⁻¹' Z)
    rw [← Set.preimage_iUnion, hU]
  · intro w
    have h := isStrictNormalCrossingsFamilyAt_preimageCloseds e.inv (Fin.append V (strictTransforms c₁ Z D)) w (hL _)
    have hf : Fin.append (fun j => preimageCloseds e.inv (V j)) (strictTransforms (e.inv ≫ c₁) Z D) =
        fun i => preimageCloseds e.inv (Fin.append V (strictTransforms c₁ Z D) i) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
        exact strictTransform_isIso_comp e.inv c₁ Z (D j)
    rw [hf]
    exact h

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
