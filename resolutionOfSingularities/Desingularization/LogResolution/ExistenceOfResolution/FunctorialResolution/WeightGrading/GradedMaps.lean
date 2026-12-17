import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradedMaps
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.mem_weight_of_local {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {U : X.affineOpens} (hU : U ∈ g.St)
    (s : Γ(X, U.1)) (l : ℤ)
    (hloc : ∀ x ∈ U.1, ∃ W ∈ g.St, ∃ h : W.1 ≤ U.1, x ∈ W.1 ∧ X.presheaf.map (homOfLE h).op s ∈ g.wt W l) :
    s ∈ g.wt U l := by
  obtain ⟨-, -, hgr, hres, -⟩ := hg
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hgr U hU).1 (hgr U hU).2
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_of_decompose_eq_zero (g.wt U) fun j hj => ?_
  rw [← Ideal.mem_bot, U.2.mem_ideal_iff]
  intro x hx
  rw [Ideal.map_bot, Ideal.mem_bot]
  obtain ⟨W, hW, hWU, hxW, hsW⟩ := hloc x hx
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt W) (hgr W hW).1 (hgr W hW).2
  have h0 := DirectSum.decompose_of_mem_ne (g.wt W) hsW (Ne.symm hj)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded _ (fun m a ha => hres U hU W hW hWU m a ha)] at h0
  rw [← X.presheaf.germ_res_apply (homOfLE hWU) x hxW]
  erw [h0]
  exact map_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.map_comp_app_eq {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) {U : X.Opens} {W : Y.Opens} {W'' : Z.Opens}
    (h1 : W ≤ f ⁻¹ᵁ U) (h2 : W'' ≤ g ⁻¹ᵁ W) (h3 : W'' ≤ (g ≫ f) ⁻¹ᵁ U) (s : Γ(X, U)) :
    Z.presheaf.map (homOfLE h3).op ((g ≫ f).app U s) =
      Z.presheaf.map (homOfLE h2).op (g.app W (Y.presheaf.map (homOfLE h1).op (f.app U s))) := by
  change ((g ≫ f).appLE U W'' h3).hom s = (g.appLE W W'' h2).hom ((f.appLE U W h1).hom s)
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE g f U W W'' h1 h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_graded_open_in_preimage (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.HomogeneousBasicNeighborhoods.{u}) {X Y : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hX : gX.IsGradedCover) (hY : gY.IsGradedCover)
    (f : Y ⟶ X) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f) (y : Y) (U : X.affineOpens) (hU : U ∈ gX.St) (hyU : f.base y ∈ U.1) :
    ∃ W ∈ gY.St, y ∈ W.1 ∧ W.1 ≤ f ⁻¹ᵁ U.1 := by
  obtain ⟨U0, hU0, U1, hU1, hyU0, hle⟩ := hf.1 y
  obtain ⟨U2, hU2, hyU2, hU2U, hU2U1⟩ := hX.2.1 U hU U1 hU1 (f.base y) hyU (hle hyU0)
  obtain ⟨l, s, hs, hys, hsle⟩ := hN X gX hX U1 hU1 U2 hU2 hU2U1 (f.base y) hyU2
  have hs' := hf.2 U1 hU1 U0 hU0 hle l s hs
  refine ⟨Y.affineBasicOpen (Y.presheaf.map (homOfLE hle).op (f.app U1.1 s)), hY.2.2.2.2 U0 hU0 l _ hs', ?_, ?_⟩
  · show y ∈ Y.basicOpen (Y.presheaf.map (homOfLE hle).op (f.app U1.1 s))
    rw [Scheme.basicOpen_res]
    refine ⟨hyU0, ?_⟩
    rw [← Scheme.preimage_basicOpen]
    exact hys
  · show Y.basicOpen (Y.presheaf.map (homOfLE hle).op (f.app U1.1 s)) ≤ f ⁻¹ᵁ U.1
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_le_right.trans (fun z hz => hU2U (hsle hz))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isGradedHom_comp (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.HomogeneousBasicNeighborhoods.{u}) {X Y Z : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (gZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Z)
    (hX : gX.IsGradedCover) (hY : gY.IsGradedCover) (hZ : gZ.IsGradedCover) (f : Y ⟶ X) (g : Z ⟶ Y) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gY gZ g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gZ (g ≫ f) := by
  refine ⟨fun z => ?_, fun U hU U'' hU'' h l s hs => ?_⟩
  · obtain ⟨U, hU, hzU⟩ := hX.1 (f.base (g.base z))
    obtain ⟨W, hW, hzW, hWU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_graded_open_in_preimage hN gX gY hX hY f hf (g.base z) U hU hzU
    obtain ⟨W'', hW'', hzW'', hW''W⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_graded_open_in_preimage hN gY gZ hY hZ g hg z W hW hzW
    exact ⟨W'', hW'', U, hU, hzW'', fun x hx => hWU (hW''W hx)⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.mem_weight_of_local gZ hZ hU'' _ l fun z hz => ?_
    have hzU : f.base (g.base z) ∈ U.1 := h hz
    obtain ⟨W, hW, hzW, hWU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_graded_open_in_preimage hN gX gY hX hY f hf (g.base z) U hU hzU
    obtain ⟨W0, hW0, hzW0, hW0W⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_graded_open_in_preimage hN gY gZ hY hZ g hg z W hW hzW
    obtain ⟨W'', hW'', hzW'', hW''U'', hW''W0⟩ := hZ.2.1 U'' hU'' W0 hW0 z hz hzW0
    refine ⟨W'', hW'', hW''U'', hzW'', ?_⟩
    have h2 : W''.1 ≤ g ⁻¹ᵁ W.1 := hW''W0.trans hW0W
    have h3 : W''.1 ≤ (g ≫ f) ⁻¹ᵁ U.1 := hW''U''.trans h
    have e : Z.presheaf.map (homOfLE hW''U'').op (Z.presheaf.map (homOfLE h).op ((g ≫ f).app U.1 s)) =
        Z.presheaf.map (homOfLE h3).op ((g ≫ f).app U.1 s) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_map_homOfLE _ _ _ _
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.map_comp_app_eq f g hWU h2 h3 s]
    exact hg.2 W hW W'' hW'' h2 l _ (hf.2 U hU W hW hWU l s hs)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradedMaps
