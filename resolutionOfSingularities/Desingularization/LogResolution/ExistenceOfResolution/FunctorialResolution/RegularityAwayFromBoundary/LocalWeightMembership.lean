import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.LocalWeightMembership
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.mem_weight_of_local {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hok : g.IsGradedCover) {U : X.affineOpens} (hU : U ∈ g.St)
    (s : Γ(X, U.1)) (l : ℤ)
    (h : ∀ x ∈ U.1, ∃ W ∈ g.St, x ∈ W.1 ∧ ∃ hW : W.1 ≤ U.1, X.presheaf.map (homOfLE hW).op s ∈ g.wt W l) :
    s ∈ g.wt U l := by
  classical
  obtain ⟨-, -, hgr, hres, -⟩ := hok
  let _ : DirectSum.Decomposition (g.wt U) := (hgr U hU).1.chooseDecomposition
  have key : ∀ m, m ≠ l → ((DirectSum.decompose (g.wt U) s m : Γ(X, U.1))) = 0 := by
    intro m hm
    apply TopCat.Presheaf.section_ext X.sheaf U.1
    intro x hx
    obtain ⟨W, hW, hxW, hWU, hs⟩ := h x hx
    let _ : DirectSum.Decomposition (g.wt W) := (hgr W hW).1.chooseDecomposition
    have hcomm : ∀ a : Γ(X, U.1), X.presheaf.map (homOfLE hWU).op (DirectSum.decompose (g.wt U) a m : Γ(X, U.1)) =
        (DirectSum.decompose (g.wt W) (X.presheaf.map (homOfLE hWU).op a) m : Γ(X, W.1)) := by
      intro a
      refine DirectSum.Decomposition.inductionOn (g.wt U) (motive := fun a => X.presheaf.map (homOfLE hWU).op
        (DirectSum.decompose (g.wt U) a m : Γ(X, U.1)) =
        (DirectSum.decompose (g.wt W) (X.presheaf.map (homOfLE hWU).op a) m : Γ(X, W.1))) ?_ ?_ ?_ a
      · simp
      · intro i b
        have hb' : X.presheaf.map (homOfLE hWU).op (b : Γ(X, U.1)) ∈ g.wt W i := hres U hU W hW hWU i b b.2
        by_cases him : i = m
        · subst him
          rw [DirectSum.decompose_of_mem_same _ b.2, DirectSum.decompose_of_mem_same _ hb']
        · rw [DirectSum.decompose_of_mem_ne _ b.2 him, DirectSum.decompose_of_mem_ne _ hb' him, map_zero]
      · intro a b ha hb
        simp only [DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add, ha, hb]
    have h0 : X.presheaf.map (homOfLE hWU).op (DirectSum.decompose (g.wt U) s m : Γ(X, U.1)) = 0 := by
      rw [hcomm, DirectSum.decompose_of_mem_ne _ hs (Ne.symm hm)]
    have e1 := X.presheaf.germ_res_apply (homOfLE hWU) x hxW (DirectSum.decompose (g.wt U) s m : Γ(X, U.1))
    rw [h0, map_zero] at e1
    show X.presheaf.germ _ x hx _ = X.presheaf.germ _ x hx 0
    rw [map_zero]
    exact e1.symm
  have hsum := DirectSum.sum_support_decompose (g.wt U) s
  rw [Finset.sum_eq_single l (fun b _ hb => key b hb) (fun hl => by
    rw [DFinsupp.notMem_support_iff.mp hl]; rfl)] at hsum
  rw [← hsum]
  exact (DirectSum.decompose (g.wt U) s l).2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.LocalWeightMembership
