import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.Multiplicativity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {W : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mul_mem_idealSections {I J : W.IdealSheafData} {V : W.Opens} {a b : Γ(W, V)} (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V)
    (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J V) : a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I * J) V := by
  intro O hO
  rw [map_mul, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  exact Ideal.mul_mem_mul (ha O hO) (hb O hO)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.one_mem_idealSections_one (V : W.Opens) : (1 : Γ(W, V)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (1 : W.IdealSheafData) V := by
  intro O hO
  show _ ∈ (⊤ : W.IdealSheafData).ideal O
  rw [Scheme.IdealSheafData.ideal_top]
  exact Submodule.mem_top

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pow_mem_idealSections {I : W.IdealSheafData} {V : W.Opens} {a : Γ(W, V)} (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V) (k : ℕ) :
    a ^ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I ^ k) V := by
  induction k with
  | zero => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.one_mem_idealSections_one (W := W) V
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mul_mem_idealSections ih ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.le_nonvanishingLocus (I : W.IdealSheafData) (V : W.Opens) (s : Γ(W, V)) (O : W.affineOpens) (hV : O.1 ≤ V)
    (h : I.ideal O = Ideal.span {W.presheaf.map (homOfLE hV).op s}) : O.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s := by
  intro x hx
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus
  simp only [TopologicalSpace.Opens.mem_iSup]
  exact ⟨O, hV, h, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.specSectionHom_restrict {A : Type u} [CommRing A] (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    _root_.Desingularization.Blowup.sectionsRingHom ρ V r = (W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
      (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ r) :=
  _root_.Desingularization.Blowup.sectionsRingHom_restrict ρ le_top r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.specSectionHom_top_bijective {A : Type u} [CommRing A] (ρ : W ⟶ Spec (CommRingCat.of A))
    (h : Function.Bijective ρ.appTop) : Function.Bijective (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤) := by
  unfold _root_.Desingularization.Blowup.sectionsRingHom
  rw [CommRingCat.hom_comp, RingHom.coe_comp]
  refine Function.Bijective.comp ?_ (ConcreteCategory.bijective_of_isIso _)
  rw [Scheme.Hom.appLE]
  rw [CommRingCat.hom_comp, RingHom.coe_comp]
  refine Function.Bijective.comp ?_ h
  have hh : (homOfLE (le_top.trans (Scheme.Hom.preimage_top ρ).ge) : (⊤ : W.Opens) ⟶ ρ ⁻¹ᵁ ⊤).op =
      eqToHom (congrArg Opposite.op (Scheme.Hom.preimage_top ρ)) := Subsingleton.elim _ _
  rw [hh, eqToHom_map]
  exact ConcreteCategory.bijective_of_isIso _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.Multiplicativity
