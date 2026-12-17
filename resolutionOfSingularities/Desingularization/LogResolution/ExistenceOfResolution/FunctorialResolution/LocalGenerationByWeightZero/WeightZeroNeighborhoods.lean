import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.FlatPullbackGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightZeroNeighborhoods
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.mem_weight_of_cover {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {U : X.affineOpens} (hU : U ∈ g.St)
    (t : Γ(X, U.1)) (l : ℤ)
    (h : ∀ y ∈ U.1, ∃ V ∈ g.St, ∃ hVU : V.1 ≤ U.1, y ∈ V.1 ∧ (X.presheaf.map (homOfLE hVU).op).hom t ∈ g.wt V l) :
    t ∈ g.wt U l := by
  obtain ⟨-, -, hgr, hres, -⟩ := hg
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hgr U hU).1 (hgr U hU).2
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_of_decompose_eq_zero (g.wt U) fun j hj => ?_
  rw [← Ideal.mem_bot, U.2.mem_ideal_iff]
  intro x hx
  rw [Ideal.map_bot, Ideal.mem_bot]
  obtain ⟨V, hV, hVU, hxV, htV⟩ := h x hx
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt V) (hgr V hV).1 (hgr V hV).2
  have h0 := DirectSum.decompose_of_mem_ne (g.wt V) htV (Ne.symm hj)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded _ (fun m a ha => hres U hU V hV hVU m a ha)] at h0
  rw [← X.presheaf.germ_res_apply (homOfLE hVU) x hxV]
  erw [h0]
  exact map_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_app_eq_appLE {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    Y.presheaf.map (homOfLE h).op (f.app U s) = f.appLE U V h s := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_appLE_apply {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (e1 : V ≤ f ⁻¹ᵁ U) (e2 : W ≤ g ⁻¹ᵁ V) (s : Γ(X, U)) :
    g.appLE V W e2 (f.appLE U V e1 s) = (g ≫ f).appLE U W (e2.trans (g.preimage_mono e1)) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_map_apply {X Y : Scheme.{u}} (f : Y ⟶ X) {U U' : X.Opens} {V : Y.Opens} (i : U' ≤ U)
    (e : V ≤ f ⁻¹ᵁ U') (s : Γ(X, U)) :
    f.appLE U' V e (X.presheaf.map (homOfLE i).op s) = f.appLE U V (e.trans (f.preimage_mono i)) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) : D.U.Ifff.subscheme ⟶ E.EE :=
  D.φ ≫ (D.ν ≫ D.Er.I.subschemeι) ≫ D.q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.torsorGrading_appLE_mem_weight_zero {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (U0 : E.EE.affineOpens)
    (UE : Er.EE.affineOpens) (hU : UE.1 = q ⁻¹ᵁ U0.1) (g : Γ(E.EE, U0.1)) :
    (q.appLE U0.1 UE.1 hU.le).hom g ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt UE 0 := by
  have hgen : (Er.EE.presheaf.map (homOfLE hU.le).op).hom ((q.app U0.1).hom g) *
      (Er.EE.presheaf.map (homOfLE le_top).op).hom
        (Er.T' ^ (0 : ℕ) * ((Er.w_unit.unit ^ (0 : ℤ) : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤))) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt UE 0 :=
    AddSubgroup.subset_closure ⟨U0, hU, g, 0, 0, by simp, rfl⟩
  simp only [pow_zero, zpow_zero, Units.val_one, mul_one, map_one] at hgen
  exact hgen

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_stable_weight_zero_neighborhood {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (y : D.U.Ifff.subscheme) (V' : D.U.Ifff.subscheme.affineOpens) (hV' : V' ∈ D.gY.St)
    (hyV : y ∈ V'.1) (V0 : E.EE.affineOpens) (hy0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D y ∈ V0.1) :
    ∃ W' ∈ D.gY.St, ∃ hW : W'.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D ⁻¹ᵁ V0.1, y ∈ W'.1 ∧ W'.1 ≤ V'.1 ∧
      ∀ b : Γ(E.EE, V0.1), ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D).appLE V0.1 W'.1 hW).hom b ∈ D.gY.wt W' 0 := by
  obtain ⟨-, -, -, -, -, -, -, hgN, hgY, hUp, hφ, -, -⟩ := hD
  obtain ⟨UN, hUN, UE, ⟨U0, hU0⟩, hnUN, hUNE⟩ := hUp.1 (D.φ y)
  have he0 : D.q ((D.ν ≫ D.Er.I.subschemeι) (D.φ y)) ∈ U0.1 := by
    have h1 := hUNE hnUN
    rw [hU0] at h1
    exact h1
  have heV : D.q ((D.ν ≫ D.Er.I.subschemeι) (D.φ y)) ∈ V0.1 := by
    simpa only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection, Scheme.Hom.comp_apply] using hy0
  obtain ⟨g0, hg0V, heg0⟩ := U0.2.exists_basicOpen_le ⟨_, heV⟩ he0
  have hUNq : UN.1 ≤ ((D.ν ≫ D.Er.I.subschemeι) ≫ D.q) ⁻¹ᵁ U0.1 := by
    intro z hz
    have h1 := hUNE hz
    rw [hU0] at h1
    exact h1
  have ht0 := hUp.2 UE ⟨U0, hU0⟩ UN hUN hUNE 0 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.torsorGrading_appLE_mem_weight_zero D.Er D.q U0 UE hU0 g0)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_app_eq_appLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_appLE_apply] at ht0
  let UN' := D.Nu.affineBasicOpen ((((D.ν ≫ D.Er.I.subschemeι) ≫ D.q).appLE U0.1 UN.1 hUNq).hom g0)
  have hUN' : UN' ∈ D.gN.St := hgN.2.2.2.2 UN hUN 0 _ ht0
  have hUN'1 : UN'.1 = UN.1 ⊓ ((D.ν ≫ D.Er.I.subschemeι) ≫ D.q) ⁻¹ᵁ E.EE.basicOpen g0 :=
    Scheme.basicOpen_appLE _ _ _ _ _
  have hnUN' : D.φ y ∈ UN'.1 := by
    rw [hUN'1]
    exact ⟨hnUN, heg0⟩
  obtain ⟨W', hW', hyW', hW'V, hW'N⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage D.gN D.gY hgN hgY D.φ hφ y UN' hUN' hnUN' V' hV' hyV
  have hW'0 : W'.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D ⁻¹ᵁ E.EE.basicOpen g0 := by
    intro z hz
    have h1 := hW'N hz
    have h2 : D.φ z ∈ UN'.1 := h1
    rw [hUN'1] at h2
    show (D.φ ≫ (D.ν ≫ D.Er.I.subschemeι) ≫ D.q) z ∈ E.EE.basicOpen g0
    rw [Scheme.Hom.comp_apply]
    exact h2.2
  have hW : W'.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D ⁻¹ᵁ V0.1 := fun z hz => hg0V (hW'0 hz)
  refine ⟨W', hW', hW, hyW', hW'V, fun b => ?_⟩
  let D0 := E.EE.affineBasicOpen g0
  let s0 := (D.q.appLE U0.1 UE.1 hU0.le).hom g0
  let UE1 := D.Er.EE.affineBasicOpen s0
  have hUE1 : UE1.1 = D.q ⁻¹ᵁ D0.1 := by
    show D.Er.EE.basicOpen s0 = D.q ⁻¹ᵁ E.EE.basicOpen g0
    rw [Scheme.basicOpen_appLE]
    refine inf_eq_right.mpr fun z hz => ?_
    rw [hU0]
    exact E.EE.basicOpen_le g0 hz
  have hg0V' : D0.1 ≤ V0.1 := hg0V
  have hs1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.torsorGrading_appLE_mem_weight_zero D.Er D.q D0 UE1 hUE1 ((E.EE.presheaf.map (homOfLE hg0V').op).hom b)
  have hUN'E1 : UN'.1 ≤ (D.ν ≫ D.Er.I.subschemeι) ⁻¹ᵁ UE1.1 := by
    intro z hz
    rw [hUN'1] at hz
    show (D.ν ≫ D.Er.I.subschemeι) z ∈ UE1.1
    rw [hUE1]
    show D.q ((D.ν ≫ D.Er.I.subschemeι) z) ∈ E.EE.basicOpen g0
    rw [← Scheme.Hom.comp_apply]
    exact hz.2
  have ht1 := hUp.2 UE1 ⟨D0, hUE1⟩ UN' hUN' hUN'E1 0 _ hs1
  have hw := hφ.2 UN' hUN' W' hW' hW'N 0 _ ht1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_app_eq_appLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_app_eq_appLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_appLE_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_appLE_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_map_apply] at hw
  exact hw

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightZeroNeighborhoods
