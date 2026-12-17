import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.map_germ_ideal_eq_of_le {X : Scheme.{u}} (I : X.IdealSheafData) {U W : X.affineOpens} (h : W ≤ U)
    (x : X) (hx : x ∈ (W : X.Opens)) :
    (I.ideal U).map (X.presheaf.germ U.1 x (h hx)).hom =
      (I.ideal W).map (X.presheaf.germ W.1 x hx).hom := by
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  exact (X.presheaf.germ_res _ x hx).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (x : X)
    (hx : x ∈ (U : X.Opens)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  have key : ∀ (U' : X.affineOpens) (hx' : x ∈ (U' : X.Opens)),
      (I.ideal U').map (X.presheaf.germ U'.1 x hx').hom =
        (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
    intro U' hx'
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((U.1 ⊓ U'.1 : X.Opens) : Set X) from ⟨hx, hx'⟩) (U.1 ⊓ U'.1).isOpen
    let W' : X.affineOpens := ⟨W, hW⟩
    have h1 : W' ≤ U := fun y hy => (hWle hy).1
    have h2 : W' ≤ U' := fun y hy => (hWle hy).2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.map_germ_ideal_eq_of_le I h2 x hxW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.map_germ_ideal_eq_of_le I h1 x hxW]
  apply le_antisymm
  · exact iSup₂_le fun U' hx' => (key U' hx').le
  · exact le_iSup₂_of_le (f := fun (U' : X.affineOpens) (hx' : x ∈ (U' : X.Opens)) =>
      (I.ideal U').map (X.presheaf.germ U'.1 x hx').hom) U hx le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ext_of_stalkIdeal_eq {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J x) : I = J := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [U.2.ideal_ext_iff]
  intro x hx
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I U x hx, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ J U x hx, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (q : X ⟶ Y) (z : X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal (I.comap q) z = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I (q z)).map (q.stalkMap z).hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q z)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ ((q ⁻¹ᵁ U : X.Opens) : Set X) from hzU) (q ⁻¹ᵁ U).isOpen
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ (I.comap q) ⟨V, hV⟩ z hzV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I ⟨U, hU⟩ (q z) hzU,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le I q ⟨U, hU⟩ ⟨V, hV⟩ hVle, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.germ_appLE_eq_stalkMap_germ q U V hVle z hzV t

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_stalkSpecializes {X : Scheme.{u}} (I : X.IdealSheafData) {x0 x : X} (h : x0 ⤳ x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I x0 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I x).map (X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hx0 : x0 ∈ U := h.mem_open U.isOpen hxU
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I ⟨U, hU⟩ x0 hx0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I ⟨U, hU⟩ x hxU, Ideal.map_map,
    ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.FiberComapDeterminedByStalkIdeals.{u} := by
  intro Xy Y Py hPy J1 J2 y h
  have := hPy
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ext_of_stalkIdeal_eq
  intro z
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_comap]
  congr 1
  have hx0 : Py (pullback.fst Py (Y.fromSpecStalk y) z) ⤳ y := by
    have e : Py (pullback.fst Py (Y.fromSpecStalk y) z) =
        Y.fromSpecStalk y (pullback.snd Py (Y.fromSpecStalk y) z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [e]
    have hm := Set.mem_range_self (f := Y.fromSpecStalk y) (pullback.snd Py (Y.fromSpecStalk y) z)
    rw [Scheme.range_fromSpecStalk] at hm
    exact hm
  set x0 := pullback.fst Py (Y.fromSpecStalk y) z
  have hcl : IsClosed (Py '' closure {x0}) := Py.isClosedMap _ isClosed_closure
  have hy : y ∈ Py '' closure {x0} := hx0.mem_closed hcl ⟨x0, subset_closure rfl, rfl⟩
  obtain ⟨x, hxc, hxy⟩ := hy
  have hsp : x0 ⤳ x := specializes_iff_mem_closure.2 hxc
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_stalkSpecializes J1 hsp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_stalkSpecializes J2 hsp, h x hxy]

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
