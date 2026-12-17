import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.HomogeneousBasicOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap_restrict (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (V U' : X.affineOpens) (hV : V ∈ c.charts) (hU' : U' ∈ c.charts)
    (h : U'.1 ≤ V.1) (g : Γ(X, V.1)) (hg : X.basicOpen g ≤ U'.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap c V g = ((AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map (homOfLE hg).op).hom).comp (c.coaction U')).comp
      (X.presheaf.map (homOfLE h).op).hom := by
  ext a : 1
  refine LaurentPolynomial.ext fun m => ?_
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
  rw [hc.2.2.2.2.1 V hV U' hU' h a m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.presheaf_map_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap_spec (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (V U' : X.affineOpens) (hV : V ∈ c.charts) (hU' : U' ∈ c.charts)
    (h : U'.1 ≤ V.1) (g : Γ(X, V.1)) (hg : X.basicOpen g ≤ U'.1) :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap c V g)) ≫ V.2.fromSpec =
      Spec.map (CommRingCat.ofHom ((AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map (homOfLE hg).op).hom).comp
        (c.coaction U'))) ≫ U'.2.fromSpec := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap_restrict c hc V U' hV hU' h g hg, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    CommRingCat.ofHom_hom]
  congr 1
  exact IsAffineOpen.map_fromSpec V.2 U'.2 (homOfLE h).op

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem {U : X.Opens} (hU : IsAffineOpen U) (z : Spec Γ(X, U)) : hU.fromSpec z ∈ U := by
  have h := Set.mem_range_self (f := hU.fromSpec) z
  rw [hU.range_fromSpec] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_homogeneous_basicOpen_in_inter (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (V U3 : X.affineOpens) (hV : V ∈ c.charts) (hU3 : U3 ∈ c.charts)
    (y : X) (hyV : y ∈ V.1) (hyU : y ∈ U3.1) :
    ∃ (f : Γ(X, V.1)) (l : ℤ), c.coaction V f = AddMonoidAlgebra.single l f ∧ y ∈ X.basicOpen f ∧
      X.basicOpen f ≤ U3.1 := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.stable_of_local c hc V hV U3.1 (fun y' hy'V hy'U => ?_) y hyV hyU
  obtain ⟨U4, hU4, hy4, h4V, h4U⟩ := hc.2.1 V hV U3 hU3 y' hy'V hy'U
  obtain ⟨g, hg4, hyg⟩ := V.2.exists_basicOpen_le ⟨y', hy4⟩ hy'V
  refine ⟨g, hyg, fun z => ?_⟩
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap_spec c hc V U4 hV hU4 h4V g hg4
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  exact h4U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem U4.2 _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.HomogeneousBasicOpens
