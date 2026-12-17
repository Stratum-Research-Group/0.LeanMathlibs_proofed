import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Existence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderAtGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.LocallyGeneratedStalks
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.mem_ideal_iff_germ_mem_stalk_ideal {V : Scheme.{u}} (I : V.IdealSheafData) (U : V.affineOpens) (t : Γ(V, U.1)) :
    t ∈ I.ideal U ↔ ∀ (y : V) (hy : y ∈ U.1), V.presheaf.germ U.1 y hy t ∈ _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I y := by
  rw [U.2.mem_ideal_iff]
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I y U hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.germ_mem_of_mem_ideal_of_stalks {V : Scheme.{u}} (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (U : V.affineOpens)
    {t : Γ(V, U.1)} (ht : t ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J).ideal U) (y : V) (hy : y ∈ U.1) :
    V.presheaf.germ U.1 y hy t ∈ J y := by
  have h : t ∈ ⨅ x : U.1, (J x.1).comap (V.presheaf.germ U.1 x.1 x.2).hom :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U ht
  simp only [Submodule.mem_iInf, Ideal.mem_comap] at h
  exact h ⟨y, hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.stalk_ideal_of_stalks_eq {V : Scheme.{u}} (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V J) (x : V) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J) x = J x := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.idealSheafOfStalks_exists V J hJ
  have h1 : I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U t ht => ?_
    simp only [Submodule.mem_iInf, Ideal.mem_comap]
    intro y
    rw [← hI y.1, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I y.1 U y.2]
    exact Ideal.mem_map_of_mem _ ht
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J ≤ I := by
    rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.le_iff_forall_stalkIdeal_le]
    intro y
    obtain ⟨U, hyU, -⟩ := hJ y
    rw [hI y, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ _ y U hyU, Ideal.map_le_iff_le_comap]
    intro t ht
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.germ_mem_of_mem_ideal_of_stalks J U ht y hyU
  rw [le_antisymm h2 h1]
  exact hI x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.locally_generated_pullback {V V' : Scheme.{u}} (g : V' ⟶ V) (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V' (fun y => (J (g.base y)).map (g.stalkMap y).hom) := by
  classical
  intro y
  obtain ⟨U, hU, s, hs⟩ := hJ (g.base y)
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWle⟩ := V'.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ ((g ⁻¹ᵁ U.1 : V'.Opens) : Set V') from hU) (g ⁻¹ᵁ U.1).isOpen
  have hWle' : W ≤ g ⁻¹ᵁ U.1 := hWle
  refine ⟨⟨W, hW⟩, hyW, s.image (g.appLE U.1 W hWle').hom, fun z hz => ?_⟩
  show (J (g.base z)).map (g.stalkMap z).hom = _
  rw [hs (g.base z) (hWle' hz), Ideal.map_span, Set.image_image, Finset.coe_image, Set.image_image]
  congr 1
  refine Set.image_congr fun a _ => ?_
  have key : g.appLE U.1 W hWle' ≫ V'.presheaf.germ W z hz
      = V.presheaf.germ U.1 (g.base z) (hWle' hz) ≫ g.stalkMap z := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  have := congrArg (fun φ => CommRingCat.Hom.hom φ a) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  exact this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.ideal_sheaf_of_locally_generated_stalks : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IdealSheafOfStalksProperties.{u} := by
  intro V J hJ
  refine ⟨fun x => ?_, fun U s hs => ?_, fun V' g => ?_⟩
  · exact (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_ne_top _ x).trans (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.stalk_ideal_of_stalks_eq J hJ])
  · ext t
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.mem_ideal_iff_germ_mem_stalk_ideal, U.2.mem_ideal_iff (I := Ideal.span (↑s : Set Γ(V, U.1)))]
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.stalk_ideal_of_stalks_eq J hJ, hs y hy, Ideal.map_span]
  · have hJ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.locally_generated_pullback g J hJ
    have hst : ∀ y : V', _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J).comap g) y =
        _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V' (fun y => (J (g.base y)).map (g.stalkMap y).hom)) y := by
      intro y
      rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.stalk_ideal_of_stalks_eq J hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.stalk_ideal_of_stalks_eq _ hJ']
    apply le_antisymm
    · rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.le_iff_forall_stalkIdeal_le]
      exact fun y => (hst y).le
    · rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.le_iff_forall_stalkIdeal_le]
      exact fun y => (hst y).ge

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkIdealSheaf.LocallyGeneratedStalks
