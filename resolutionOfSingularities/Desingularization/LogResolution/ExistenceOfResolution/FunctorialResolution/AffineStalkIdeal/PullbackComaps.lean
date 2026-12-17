import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.PullbackComaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_eq_of_comp {Xy Y Z W : Scheme.{u}} (Py : Xy ⟶ Y) (J1 J2 : Xy.IdealSheafData)
    (s : W ⟶ Z) (t : Z ⟶ Y) (u : W ⟶ Y) (hst : s ≫ t = u)
    (h : J1.comap (pullback.fst Py t) = J2.comap (pullback.fst Py t)) :
    J1.comap (pullback.fst Py u) = J2.comap (pullback.fst Py u) := by
  subst hst
  have hq : pullback.lift (pullback.fst Py (s ≫ t)) (pullback.snd Py (s ≫ t) ≫ s)
      (by rw [pullback.condition, Category.assoc]) ≫ pullback.fst Py t = pullback.fst Py (s ≫ t) :=
    pullback.lift_fst _ _ _
  rw [← hq, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_fromSpecStalk_eq_of_specializes {Xy Y : Scheme.{u}} (Py : Xy ⟶ Y) (J1 J2 : Xy.IdealSheafData) {y0 y1 : Y}
    (h : y0 ⤳ y1)
    (hE : J1.comap (pullback.fst Py (Y.fromSpecStalk y1)) = J2.comap (pullback.fst Py (Y.fromSpecStalk y1))) :
    J1.comap (pullback.fst Py (Y.fromSpecStalk y0)) = J2.comap (pullback.fst Py (Y.fromSpecStalk y0)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_eq_of_comp Py J1 J2 _ _ _ (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h) hE

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_pullbackSnd_eq_iff {Xy Y Y1 Z : Scheme.{u}} (Py : Xy ⟶ Y) (ι : Y1 ⟶ Y) (s : Z ⟶ Y1)
    (J1 J2 : Xy.IdealSheafData) :
    (J1.comap (pullback.fst Py ι)).comap (pullback.fst (pullback.snd Py ι) s) =
        (J2.comap (pullback.fst Py ι)).comap (pullback.fst (pullback.snd Py ι) s) ↔
      J1.comap (pullback.fst Py (s ≫ ι)) = J2.comap (pullback.fst Py (s ≫ ι)) := by
  have he := pullbackLeftPullbackSndIso_hom_fst Py ι s
  have key : ∀ J : Xy.IdealSheafData, (J.comap (pullback.fst Py ι)).comap
      (pullback.fst (pullback.snd Py ι) s) =
        (J.comap (pullback.fst Py (s ≫ ι))).comap (pullbackLeftPullbackSndIso Py ι s).hom := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, he]
  have inj : ∀ J : (pullback Py (s ≫ ι)).IdealSheafData,
      (J.comap (pullbackLeftPullbackSndIso Py ι s).hom).comap (pullbackLeftPullbackSndIso Py ι s).inv = J := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [key, key]
  constructor
  · intro h
    rw [← inj (J1.comap _), h, inj]
  · intro h
    rw [h]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.PullbackComaps
