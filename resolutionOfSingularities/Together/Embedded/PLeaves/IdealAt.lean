import Mathlib
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

theorem idealAt_eq_map_germ {Y : Scheme.{u}} (K : Y.IdealSheafData) (U : Y.affineOpens) (y : Y)
    (hy : y ∈ U.1) : idealAt K y = (K.ideal U).map (Y.presheaf.germ U.1 y hy).hom := by
  apply le_antisymm
  · refine iSup₂_le fun V hyV => ?_
    obtain ⟨W, hWaff, hyW, hWle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ U.1 ⊓ V.1 from ⟨hy, hyV⟩)
    let W' : Y.affineOpens := ⟨W, hWaff⟩
    have hWU : W' ≤ U := hWle.trans inf_le_left
    have hWV : W' ≤ V := hWle.trans inf_le_right
    have eV : (K.ideal V).map (Y.presheaf.germ V.1 y hyV).hom =
        (K.ideal W').map (Y.presheaf.germ W y hyW).hom := by
      rw [← K.map_ideal hWV, Ideal.map_map, ← CommRingCat.hom_comp]
      congr 1
      exact congrArg CommRingCat.Hom.hom
        (Y.presheaf.germ_res (homOfLE (show W ≤ V.1 from hWV)) y hyW).symm
    have eU : (K.ideal U).map (Y.presheaf.germ U.1 y hy).hom =
        (K.ideal W').map (Y.presheaf.germ W y hyW).hom := by
      rw [← K.map_ideal hWU, Ideal.map_map, ← CommRingCat.hom_comp]
      congr 1
      exact congrArg CommRingCat.Hom.hom
        (Y.presheaf.germ_res (homOfLE (show W ≤ U.1 from hWU)) y hyW).symm
    rw [eV, ← eU]
  · exact le_iSup₂_of_le (f := fun (V : Y.affineOpens) (hV : y ∈ V.1) =>
      (K.ideal V).map (Y.presheaf.germ V.1 y hV).hom) U hy le_rfl

end Together.Embedded
