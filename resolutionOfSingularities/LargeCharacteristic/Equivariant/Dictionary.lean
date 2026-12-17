import LargeCharacteristic.Stage.Points
import LargeCharacteristic.InverseImageIdeal

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Equivariant

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem isAffineOpen_preimage (φ : X ⟶ X) [IsIso φ] (U : X.affineOpens) :
    IsAffineOpen (φ ⁻¹ᵁ (U : X.Opens)) := by
  exact U.2.preimage_of_isIso φ

theorem exists_preimage_eq (φ : X ⟶ X) [IsIso φ] (V : X.affineOpens) :
    ∃ U : X.affineOpens, (V : X.Opens) = φ ⁻¹ᵁ (U : X.Opens) := by
  refine ⟨⟨(inv φ) ⁻¹ᵁ (V : X.Opens), V.2.preimage_of_isIso _⟩, ?_⟩
  ext x
  change x ∈ (V : X.Opens) ↔ (inv φ) (φ x) ∈ (V : X.Opens)
  rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
  rfl

theorem appLE_bijective (φ : X ⟶ X) [IsIso φ] (U V : X.affineOpens)
    (h : (V : X.Opens) = φ ⁻¹ᵁ (U : X.Opens)) : Function.Bijective (φ.appLE U V h.le).hom := by
  have e : (homOfLE h.le : (V : X.Opens) ⟶ φ ⁻¹ᵁ (U : X.Opens)) = eqToHom h :=
    Subsingleton.elim _ _
  have e2 : φ.appLE U V h.le = φ.app U ≫ X.presheaf.map (eqToHom h).op := by
    rw [Scheme.Hom.appLE, e]
  rw [e2]
  exact ConcreteCategory.bijective_of_isIso (φ.app U ≫ X.presheaf.map (eqToHom h).op)

theorem inverseImageIdeal_eq_iff (J J' : X.IdealSheafData) (φ : X ⟶ X) [IsIso φ] :
    inverseImageIdeal J φ = J' ↔
      ∀ (U V : X.affineOpens) (h : (V : X.Opens) = φ ⁻¹ᵁ (U : X.Opens)),
        (J.ideal U).map (φ.appLE U V h.le).hom = J'.ideal V := by
  constructor
  · rintro rfl U V h
    exact (inverseImageIdeal_ideal J φ U V h.le).symm
  · intro H
    refine Scheme.IdealSheafData.ext (funext fun V => ?_)
    obtain ⟨U, hUV⟩ := exists_preimage_eq φ V
    rw [inverseImageIdeal_ideal J φ U V hUV.le]
    exact H U V hUV

theorem appLE_baseRingHom (f : X ⟶ Spec (CommRingCat.of k)) (φ : X ⟶ X) (hf : φ ≫ f = f)
    (U V : X.affineOpens) (h : (V : X.Opens) ≤ φ ⁻¹ᵁ (U : X.Opens)) (c : k) :
    (φ.appLE U V h).hom (baseRingHom f U c) = baseRingHom f V c := by
  have hg : ∀ g : X ⟶ Spec (CommRingCat.of k), g = f →
      g.appLE ⊤ V (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) = f.appLE ⊤ V le_top := fun g hg => by subst hg; rfl
  have key : f.appTop ≫ X.presheaf.map (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op ≫
      φ.appLE U V h = f.appTop ≫ X.presheaf.map (homOfLE (le_top : (V : X.Opens) ≤ ⊤)).op := by
    rw [Scheme.Hom.map_appLE]
    calc f.appTop ≫ φ.appLE ⊤ V _ = (φ ≫ f).appLE ⊤ V (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) := by
          rfl
      _ = f.appLE ⊤ V le_top := hg _ hf
      _ = _ := rfl
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op ≫ φ.appLE U V h).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : (V : X.Opens) ≤ ⊤)).op).hom c
  rw [key]

def IsStableStage (f : X ⟶ Spec (CommRingCat.of k)) (II : X.IdealSheafData) (st : Stage X) :
    Prop :=
  ∀ φ : X ⟶ X, IsIso φ → φ ≫ f = f → inverseImageIdeal II φ = II →
    ∀ l, inverseImageIdeal (st.J l) φ = st.J l

end LargeCharacteristic.Equivariant
