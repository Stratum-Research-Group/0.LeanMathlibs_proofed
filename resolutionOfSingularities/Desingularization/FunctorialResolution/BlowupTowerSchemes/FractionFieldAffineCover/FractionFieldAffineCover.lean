import Desingularization.FunctorialResolution.BlowupTowerSchemes.ChartGluing
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

noncomputable def genericSection {S : Scheme.{u}} (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (V : S.Opens)
    (h : η ⁻¹ᵁ V = ⊤) : Γ(S, V) →+* FractionRing A :=
  (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).hom.hom.comp (η.appLE V ⊤ h.ge).hom

theorem genericSection_comp {S S' : Scheme.{u}} (π : S' ⟶ S) (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S)
    (η' : Spec (CommRingCat.of (FractionRing A)) ⟶ S') (hη : η' ≫ π = η) (U : S.Opens) (U' : S'.Opens)
    (hU : U' ≤ π ⁻¹ᵁ U) (h : η ⁻¹ᵁ U = ⊤) (h' : η' ⁻¹ᵁ U' = ⊤) (x : Γ(S, U)) :
    genericSection η' U' h' (π.appLE U U' hU x) = genericSection η U h x := by
  subst hη
  have key : π.appLE U U' hU ≫ η'.appLE U' ⊤ h'.ge = (η' ≫ π).appLE U ⊤ h.ge :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  simp only [genericSection, RingHom.comp_apply, ← key, CommRingCat.hom_comp]

structure FractionFieldAffineCover (A : Type u) [CommRing A] (S : Scheme.{u}) (ι : Type u) where
  genericPoint : Spec (CommRingCat.of (FractionRing A)) ⟶ S
  chartOpen : ι → S.affineOpens
  ring : ι → Subalgebra A (FractionRing A)
  iSup_chartOpen : ⨆ i, (chartOpen i : S.Opens) = ⊤
  preimage_chartOpen : ∀ i, genericPoint ⁻¹ᵁ (chartOpen i : S.Opens) = ⊤
  inj : ∀ i, Function.Injective (genericSection genericPoint (chartOpen i) (preimage_chartOpen i))
  mem_ring_iff : ∀ i (x : FractionRing A), x ∈ ring i ↔ ∃ y, genericSection genericPoint (chartOpen i) (preimage_chartOpen i) y = x
  ring_fg : ∀ i, (ring i).FG

end Desingularization.FunctorialResolution.BlowupTowerSchemes
