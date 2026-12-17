import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.GradedHomConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousPartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.ReducedSpectra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.NeighborhoodsOfStablePoints
open AlgebraicGeometry CategoryTheory Opposite DirectSum

universe u

section

variable {n : ℕ} {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage_of_stable (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a)
    (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a)) [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    {W : X.affineOpens} (hW : W ∈ gX.St) {US : S.affineOpens} (hUS : US ∈ gS.St) (hWa : W.1 ≤ a ⁻¹ᵁ US.1)
    {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) (hV'a : V'.1 ≤ (e ≫ a) ⁻¹ᵁ US.1) (y : X') (hy : y ∈ V'.1)
    (hyW : e y ∈ W.1) : ∃ W'' ∈ gX'.St, y ∈ W''.1 ∧ W''.1 ≤ V'.1 ∧ W''.1 ≤ e ⁻¹ᵁ W.1 := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX'.wt V') (hgX'.2.2.1 V' hV').1 (hgX'.2.2.1 V' hV').2
  let Py := V'.2.primeIdealOf ⟨y, hy⟩
  have hPy : V'.2.fromSpec Py = y := V'.2.fromSpec_primeIdealOf ⟨y, hy⟩
  obtain ⟨a1, ha1le, ha1⟩ := V'.2.exists_basicOpen_le (⟨y, hyW⟩ : (e ⁻¹ᵁ W.1 : X'.Opens)) hy
  have ha1P : a1 ∉ Py.asIdeal := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 a1 Py).mp (by rw [hPy]; exact ha1)
  obtain ⟨j, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_component_not_mem (gX'.wt V') ha1P
  have hs : (decompose (gX'.wt V') a1 j : Γ(X', V'.1)) ∈ gX'.wt V' j := SetLike.coe_mem _
  have hD : X'.basicOpen (decompose (gX'.wt V') a1 j : Γ(X', V'.1)) ≤ e ⁻¹ᵁ W.1 := by
    intro z hz
    have hzV : z ∈ V'.1 := X'.basicOpen_le _ hz
    let Pz := V'.2.primeIdealOf ⟨z, hzV⟩
    have hPz : V'.2.fromSpec Pz = z := V'.2.fromSpec_primeIdealOf ⟨z, hzV⟩
    have hsz : (decompose (gX'.wt V') a1 j : Γ(X', V'.1)) ∉ Pz.asIdeal :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 _ Pz).mp (by rw [hPz]; exact hz)
    by_contra hzW
    have hc : ¬ e (V'.2.fromSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneousPartPoint (gX'.wt V') Pz)) ∈ W.1 := fun h => hzW (by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.image_mem_of_homogeneousPart_mem gX gX' gS e a hgX hgX' hgS ha hea hn hmono hW hUS hWa hV' hV'a Pz h
      rw [hPz] at this; exact this)
    have ha1c : a1 ∈ (Pz.asIdeal.homogeneousCore (gX'.wt V')).toIdeal := by
      by_contra hna
      exact hc (ha1le ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 a1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneousPartPoint (gX'.wt V') Pz)).mpr hna))
    exact hsz (Ideal.toIdeal_homogeneousCore_le _ _ ((Pz.asIdeal.homogeneousCore (gX'.wt V')).isHomogeneous j ha1c))
  refine ⟨X'.affineBasicOpen _, hgX'.2.2.2.2 V' hV' j _ hs, ?_, X'.basicOpen_le _, hD⟩
  show y ∈ X'.basicOpen _
  rw [← hPy]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 _ Py).mpr hj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.grading_hom_of_comp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomOfComp.{u} := by
  intro n X X' S gX gX' gS e a hgX hgX' hgS ha hea hred hn hmono
  have prep : ∀ (y : X') (U : X.affineOpens), U ∈ gX.St → e y ∈ U.1 → ∀ V0 : X'.affineOpens, V0 ∈ gX'.St →
      y ∈ V0.1 → ∃ W'' ∈ gX'.St, y ∈ W''.1 ∧ W''.1 ≤ V0.1 ∧ ∃ W ∈ gX.St, W.1 ≤ U.1 ∧
        ∃ hWe : W''.1 ≤ e ⁻¹ᵁ W.1, ∃ US ∈ gS.St, W.1 ≤ a ⁻¹ᵁ US.1 ∧ W''.1 ≤ (e ≫ a) ⁻¹ᵁ US.1 := by
    intro y U hU hyU V0 hV0 hyV0
    obtain ⟨W1, hW1, US, hUS, hyW1, hW1a⟩ := ha.1 (e y)
    obtain ⟨W, hW, hyW, hWU, hWW1⟩ := hgX.2.1 U hU W1 hW1 (e y) hyU hyW1
    have hyS : (e ≫ a) y ∈ US.1 := by rw [Scheme.Hom.comp_apply]; exact hW1a hyW1
    obtain ⟨V', hV', hyV', hV'V0, hV'a⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage gS gX' hgS hgX' (e ≫ a) hea y US hUS hyS V0 hV0 hyV0
    have hWa : W.1 ≤ a ⁻¹ᵁ US.1 := hWW1.trans hW1a
    obtain ⟨W'', hW'', hyW'', hW''V', hW''e⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage_of_stable gX gX' gS e a hgX hgX' hgS ha hea hn hmono hW hUS hWa hV' hV'a y hyV' hyW
    exact ⟨W'', hW'', hyW'', hW''V'.trans hV'V0, W, hW, hWU, hW''e, US, hUS, hWa, hW''V'.trans hV'a⟩
  refine ⟨fun y => ?_, fun U hU U' hU' h l s hs => ?_⟩
  · obtain ⟨U, hU, hyU⟩ := hgX.1 (e y)
    obtain ⟨V0, hV0, hyV0⟩ := hgX'.1 y
    obtain ⟨W'', hW'', hyW'', -, W, hW, hWU, hWe, -⟩ := prep y U hU hyU V0 hV0 hyV0
    exact ⟨W'', hW'', U, hU, hyW'', fun z hz => hWU (hWe hz)⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.mem_weight_of_locally_mem gX' hgX' U' hU' l _ fun y hy => ?_
    obtain ⟨W'', hW'', hyW'', hW''U', W, hW, hWU, hWe, US, hUS, hWa, hW''a⟩ := prep y U hU (h hy) U' hU' hy
    refine ⟨W'', hW'', hyW'', hW''U', ?_⟩
    have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.appLE_mem_weight_space gX gX' gS e a hgX hgX' hgS ha hea hn hmono hW hUS hWa hW'' hWe hW''a l _
      (hgX.2.2.2.1 U hU W hW hWU l s hs)
    have eq : X'.presheaf.map (homOfLE hW''U').op (X'.presheaf.map (homOfLE h).op (e.app U.1 s)) =
        e.appLE W.1 W''.1 hWe (X.presheaf.map (homOfLE hWU).op s) := by
      show (e.app U.1 ≫ X'.presheaf.map (homOfLE h).op ≫ X'.presheaf.map (homOfLE hW''U').op) s =
        (X.presheaf.map (homOfLE hWU).op ≫ e.appLE W.1 W''.1 hWe) s
      rw [Scheme.Hom.map_appLE, ← Functor.map_comp]
      rfl
    rw [eq]
    exact hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.map_homogeneous {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsValid.{u} p)
    (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.PullbackIsGradedHom.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.map_homogeneous_of_uniqueness _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.grading_hom_of_comp hG hRS

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.NeighborhoodsOfStablePoints
