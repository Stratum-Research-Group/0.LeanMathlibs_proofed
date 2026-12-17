import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_map_homOfLE {X : Scheme.{u}} {U V W : X.Opens} (h1 : W ≤ V) (h2 : V ≤ U) (h3 : W ≤ U) (t : Γ(X, U)) :
    (X.presheaf.map (homOfLE h1).op).hom ((X.presheaf.map (homOfLE h2).op).hom t) =
      (X.presheaf.map (homOfLE h3).op).hom t := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {U' : Y.Opens} (h : U' ≤ f ⁻¹ᵁ U) (t : Γ(X, ⊤)) :
    (Y.presheaf.map (homOfLE h).op).hom ((f.app U).hom ((X.presheaf.map (homOfLE le_top).op).hom t)) =
      (Y.presheaf.map (homOfLE le_top).op).hom ((f.app ⊤).hom t) := by
  have e : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ f.app U ≫ Y.presheaf.map (homOfLE h).op =
      f.app ⊤ ≫ Y.presheaf.map (homOfLE le_top).op := by
    rw [f.naturality_assoc, ← Functor.map_comp]; rfl
  exact congrArg (fun φ => φ.hom t) e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_weight_of_locally_mem {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) (t : Γ(X, ⊤)) (d : ℤ)
    (hloc : ∀ x : X, ∃ V ∈ g.St, x ∈ V.1 ∧ (X.presheaf.map (homOfLE le_top).op).hom t ∈ g.wt V d) :
    ∀ U ∈ g.St, (X.presheaf.map (homOfLE le_top).op).hom t ∈ g.wt U d := by
  intro U hU
  obtain ⟨-, hint, hgr, hres, -⟩ := hg
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hgr U hU).1 (hgr U hU).2
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_of_decompose_eq_zero (g.wt U) fun j hj => ?_
  rw [← Ideal.mem_bot, U.2.mem_ideal_iff]
  intro x hx
  rw [Ideal.map_bot, Ideal.mem_bot]
  obtain ⟨V, hV, hxV, htV⟩ := hloc x
  obtain ⟨W, hW, hxW, hWU, hWV⟩ := hint U hU V hV x hx hxV
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt W) (hgr W hW).1 (hgr W hW).2
  have htW : (X.presheaf.map (homOfLE hWU).op).hom ((X.presheaf.map (homOfLE le_top).op).hom t) ∈ g.wt W d := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_map_homOfLE hWU le_top (le_top : W.1 ≤ ⊤), ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_map_homOfLE hWV le_top (le_top : W.1 ≤ ⊤)]
    exact hres V hV W hW hWV d _ htV
  have h0 := DirectSum.decompose_of_mem_ne (g.wt W) htW (Ne.symm hj)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded _ (fun m a ha => hres U hU W hW hWU m a ha)] at h0
  rw [← X.presheaf.germ_res_apply (homOfLE hWU) x hxW]
  erw [h0]
  exact map_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_weight_of_isHom {X Y : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hgY : gY.IsGradedCover) (f : Y ⟶ X) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f)
    (t : Γ(X, ⊤)) (d : ℤ) (ht : ∀ U ∈ gX.St, (X.presheaf.map (homOfLE le_top).op).hom t ∈ gX.wt U d) :
    ∀ U' ∈ gY.St, (Y.presheaf.map (homOfLE le_top).op).hom ((f.app ⊤).hom t) ∈ gY.wt U' d := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_weight_of_locally_mem gY hgY _ d fun y => ?_
  obtain ⟨U', hU', U, hU, hyU', hle⟩ := hf.1 y
  refine ⟨U', hU', hyU', ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top f hle t]
  exact hf.2 U hU U' hU' hle d _ (ht U hU)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
