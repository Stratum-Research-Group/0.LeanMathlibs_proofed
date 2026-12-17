import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ParameterWeights
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.mem_weight_of_local {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) (U : X.affineOpens) (hU : U ∈ g.St)
    (x : Γ(X, U.1)) (l : ℤ)
    (h : ∀ y ∈ U.1, ∃ W ∈ g.St, y ∈ W.1 ∧ ∃ hWU : W.1 ≤ U.1, X.presheaf.map (homOfLE hWU).op x ∈ g.wt W l) :
    x ∈ g.wt U l := by
  classical
  obtain ⟨hint, hgm⟩ := hg.2.2.1 U hU
  let _ : DirectSum.Decomposition (g.wt U) := hint.chooseDecomposition
  let _ : GradedRing (g.wt U) := {}
  have hz : ∀ j, j ≠ l → (DirectSum.decompose (g.wt U) x j : Γ(X, U.1)) = 0 := by
    intro j hj
    apply TopCat.Presheaf.section_ext X.sheaf U.1 _ 0
    intro y hy
    obtain ⟨W, hW, hyW, hWU, hxW⟩ := h y hy
    obtain ⟨hintW, hgmW⟩ := hg.2.2.1 W hW
    let _ : DirectSum.Decomposition (g.wt W) := hintW.chooseDecomposition
    let _ : GradedRing (g.wt W) := {}
    let ρ : Γ(X, U.1) →+* Γ(X, W.1) := (X.presheaf.map (homOfLE hWU).op).hom
    have hρ : ∀ i (a : Γ(X, U.1)), a ∈ g.wt U i → ρ a ∈ g.wt W i :=
      fun i a ha => hg.2.2.2.1 U hU W hW hWU i a ha
    have hsum : ρ x = ∑ i ∈ (DirectSum.decompose (g.wt U) x).support,
        ρ (DirectSum.decompose (g.wt U) x i) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose (g.wt U) x]
      exact map_sum ρ _ _
    have key : (DirectSum.decompose (g.wt W) (ρ x) j : Γ(X, W.1)) =
        ρ (DirectSum.decompose (g.wt U) x j) := by
      rw [hsum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubgroup.val_finsetSum]
      rw [Finset.sum_eq_single j]
      · exact DirectSum.decompose_of_mem_same _ (hρ j _ (DirectSum.decompose (g.wt U) x j).2)
      · intro i _ hij
        exact DirectSum.decompose_of_mem_ne _ (hρ i _ (DirectSum.decompose (g.wt U) x i).2) hij
      · intro hj'
        rw [DFinsupp.notMem_support_iff.1 hj']
        simp
    have h0 : ρ (DirectSum.decompose (g.wt U) x j) = 0 := by
      rw [← key]
      exact DirectSum.decompose_of_mem_ne _ hxW (Ne.symm hj)
    have hg1 := X.presheaf.germ_res_apply (homOfLE hWU) y hyW
      (DirectSum.decompose (g.wt U) x j : Γ(X, U.1))
    rw [map_zero]
    show X.presheaf.germ U.1 y hy (DirectSum.decompose (g.wt U) x j : Γ(X, U.1)) = 0
    rw [← hg1]
    change X.presheaf.germ W.1 y hyW (ρ (DirectSum.decompose (g.wt U) x j)) = 0
    rw [h0, map_zero]
  rw [← DirectSum.sum_support_decompose (g.wt U) x]
  refine AddSubgroup.sum_mem _ (fun j _ => ?_)
  by_cases hj : j = l
  · subst hj
    exact (DirectSum.decompose (g.wt U) x j).2
  · rw [hz j hj]
    exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrict_app_top_eq {X Y : Scheme.{u}} (f : Y ⟶ X) (t : Γ(X, ⊤)) (U W : Y.Opens) (V : X.Opens)
    (hWU : W ≤ U) (hWV : W ≤ f ⁻¹ᵁ V) :
    Y.presheaf.map (homOfLE hWU).op (Y.presheaf.map (homOfLE le_top).op (f.appTop t)) =
      Y.presheaf.map (homOfLE hWV).op (f.app V (X.presheaf.map (homOfLE le_top).op t)) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, Scheme.Hom.naturality_assoc, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.map_mem_weight_of_isHom {X Y : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (f : Y ⟶ X) (hY : gY.IsGradedCover)
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f) (t : Γ(X, ⊤)) (l : ℤ)
    (ht : ∀ V ∈ gX.St, X.presheaf.map (homOfLE le_top).op t ∈ gX.wt V l) :
    ∀ U ∈ gY.St, Y.presheaf.map (homOfLE le_top).op (f.appTop t) ∈ gY.wt U l := by
  intro U hU
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.mem_weight_of_local gY hY U hU _ l (fun y hy => ?_)
  obtain ⟨U1, hU1, V, hV, hyU1, hle⟩ := hH.1 y
  obtain ⟨W, hW, hyW, hWU, hWU1⟩ := hY.2.1 U hU U1 hU1 y hy hyU1
  refine ⟨W, hW, hyW, hWU, ?_⟩
  have hm := hH.2 V hV W hW (hWU1.trans hle) l _ (ht V hV)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrict_app_top_eq f t U.1 W.1 V.1 hWU (hWU1.trans hle)]
  exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.parameter_mem_weight_one {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X) :
    ∀ V ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St, Er.EE.presheaf.map (homOfLE le_top).op Er.T' ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt V 1 := by
  rintro V ⟨U0, h⟩
  refine AddSubgroup.subset_closure ⟨U0, h, 1, 1, 0, by simp, ?_⟩
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.unit_mem_weight_neg {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X) :
    ∀ V ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St, Er.EE.presheaf.map (homOfLE le_top).op Er.w ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt V (-(Er.r0 : ℤ)) := by
  rintro V ⟨U0, h⟩
  refine AddSubgroup.subset_closure ⟨U0, h, 1, 0, 1, by simp, ?_⟩
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.chart_parameter_weights {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartParameterWeights.{u} p := by
  intro Tr κ δ E X hX U hU
  obtain ⟨-, -, ⟨hD, -⟩, -⟩ := hX
  obtain ⟨-, -, hr0, -, -, -, -, hgN, hgY, hH1, hH2, -, -⟩ := hD
  refine ⟨?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.map_mem_weight_of_isHom X.D.gN X.D.gY X.D.φ hgY hH2 _ 1
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.map_mem_weight_of_isHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q) X.D.gN (X.D.ν ≫ X.D.Er.I.subschemeι) hgN hH1 X.D.Er.T' 1
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.parameter_mem_weight_one X.D.Er X.D.q)) U hU
  · rw [← hr0]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.map_mem_weight_of_isHom X.D.gN X.D.gY X.D.φ hgY hH2 _ _
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.map_mem_weight_of_isHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q) X.D.gN (X.D.ν ≫ X.D.Er.I.subschemeι) hgN hH1 X.D.Er.w _
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.unit_mem_weight_neg X.D.Er X.D.q)) U hU

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ParameterWeights
