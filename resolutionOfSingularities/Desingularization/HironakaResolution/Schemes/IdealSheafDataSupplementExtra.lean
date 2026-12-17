import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Mathlib
import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

theorem comap_inv_comap_hom {X Y : Scheme.{u}} (e : X ≅ Y) (I : X.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← comap_comp, e.hom_inv_id, comap_id]

theorem eq_top_of_forall_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty]
  ext x
  simpa using h x

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  have h1 : X.presheaf.map (homOfLE e).op = 𝟙 Γ(X, ⊤) := X.presheaf.map_id (op (⊤ : X.Opens))
  calc f.appLE (⊤ : Y.Opens) (⊤ : X.Opens) e
      = f.app (⊤ : Y.Opens) ≫ X.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : Y.Opens) ≫ 𝟙 Γ(X, ⊤) := by rw [h1]
    _ = f.appTop := Category.comp_id _

end AlgebraicGeometry.Scheme.Hom

