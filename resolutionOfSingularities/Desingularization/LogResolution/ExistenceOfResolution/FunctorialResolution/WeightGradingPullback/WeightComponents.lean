import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

section
variable {R S : Type u} [CommRing R] [CommRing S] (𝒜 : ℤ → AddSubgroup R) (ℬ : ℤ → AddSubgroup S)
  [GradedRing 𝒜] [GradedRing ℬ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem (ρ : R →+* S) (hρ : ∀ l, ∀ a ∈ 𝒜 l, ρ a ∈ ℬ l) (a : R) (l : ℤ) :
    (decompose ℬ (ρ a) l : S) = ρ (decompose 𝒜 a l) := by
  classical
  have ha : ρ a = ∑ j ∈ (decompose 𝒜 a).support, ρ (decompose 𝒜 a j) := by
    rw [← map_sum, DirectSum.sum_support_decompose]
  rw [← GradedRing.proj_apply, ha, map_sum, Finset.sum_eq_single l]
  · rw [GradedRing.proj_apply, decompose_of_mem_same ℬ (hρ _ _ (SetLike.coe_mem _))]
  · intro j _ hj
    rw [GradedRing.proj_apply, decompose_of_mem_ne ℬ (hρ _ _ (SetLike.coe_mem _)) hj]
  · intro hl
    rw [DFinsupp.notMem_support_iff] at hl
    rw [hl]
    simp

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_app_map_top {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Γ(X, ⊤)) (U : X.Opens) (U' : Y.Opens) (h : U' ≤ f ⁻¹ᵁ U) :
    Y.presheaf.map (homOfLE h).op (f.app U (X.presheaf.map (homOfLE le_top).op s)) =
      Y.presheaf.map (homOfLE le_top).op (f.appTop s) := by
  have h1 := congrArg (fun g => g s) (congrArg ConcreteCategory.hom
    (f.map_appLE (V := U') (U := U) h (homOfLE (le_top : U ≤ ⊤)).op))
  have h2 := congrArg (fun g => g s) (congrArg ConcreteCategory.hom
    (f.appLE_map (V := (⊤ : Y.Opens)) (U := ⊤) (le_top) (homOfLE (le_top : U' ≤ ⊤)).op))
  simp only [CommRingCat.comp_apply] at h1 h2
  rw [Scheme.Hom.appLE] at h1
  simp only [CommRingCat.comp_apply] at h1
  rw [h1, ← h2]
  congr 2
  exact congrArg ConcreteCategory.hom (f.appLE_eq_app (U := ⊤))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_map_top {Y : Scheme.{u}} (t : Γ(Y, ⊤)) (V U : Y.Opens) (h : V ≤ U) :
    Y.presheaf.map (homOfLE h).op (Y.presheaf.map (homOfLE le_top).op t) = Y.presheaf.map (homOfLE le_top).op t := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.mem_weight_of_locally_mem {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) (U : X.affineOpens) (hU : U ∈ g.St) (l : ℤ)
    (a : Γ(X, U.1))
    (h : ∀ y ∈ U.1, ∃ V ∈ g.St, y ∈ V.1 ∧ ∃ hV : V.1 ≤ U.1, X.presheaf.map (homOfLE hV).op a ∈ g.wt V l) :
    a ∈ g.wt U l := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt U) (hg.2.2.1 U hU).1 (hg.2.2.1 U hU).2
  set b := a - (decompose (g.wt U) a l : Γ(X, U.1)) with hb
  have h3 : (decompose (g.wt U) b l : Γ(X, U.1)) = 0 := by
    rw [hb, decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      decompose_of_mem_same _ (SetLike.coe_mem _), sub_self]
  suffices hb0 : b = 0 by
    have : a = (decompose (g.wt U) a l : Γ(X, U.1)) := by rw [← sub_eq_zero]; exact hb0
    rw [this]; exact SetLike.coe_mem _
  apply TopCat.Presheaf.section_ext X.sheaf U.1
  intro y hy
  obtain ⟨V, hV, hyV, hVU, hmem⟩ := h y hy
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt V) (hg.2.2.1 V hV).1 (hg.2.2.1 V hV).2
  have hρ : ∀ m, ∀ c ∈ g.wt U m, (X.presheaf.map (homOfLE hVU).op).hom c ∈ g.wt V m :=
    fun m c hc => hg.2.2.2.1 U hU V hV hVU m c hc
  have h1 : (X.presheaf.map (homOfLE hVU).op).hom b ∈ g.wt V l := by
    rw [hb, map_sub]
    exact (g.wt V l).sub_mem hmem (hρ l _ (SetLike.coe_mem _))
  have h2 : (X.presheaf.map (homOfLE hVU).op).hom b = 0 := by
    rw [← decompose_of_mem_same (g.wt V) h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem (g.wt U) (g.wt V) _ hρ b l, h3, map_zero]
  have e1 := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) y hyV b
  have e0 := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) y hyV 0
  change X.presheaf.germ U.1 y hy b = X.presheaf.germ U.1 y hy 0
  rw [← e1, ← e0, map_zero]
  exact congrArg _ h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_globalSection_mem_weight_of_isHom {X Y : Scheme.{u}} {gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} (hgY : gY.IsGradedCover) {f : Y ⟶ X} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f)
    (s : Γ(X, ⊤)) (l : ℤ) (hs : ∀ U ∈ gX.St, X.presheaf.map (homOfLE le_top).op s ∈ gX.wt U l) :
    ∀ U' ∈ gY.St, Y.presheaf.map (homOfLE le_top).op (f.appTop s) ∈ gY.wt U' l := by
  intro U' hU'
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.mem_weight_of_locally_mem gY hgY U' hU' l
  intro y hy
  obtain ⟨U1, hU1, U, hU, hy1, h1⟩ := hf.1 y
  have hm1 : Y.presheaf.map (homOfLE le_top).op (f.appTop s) ∈ gY.wt U1 l := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_app_map_top f s U.1 U1.1 h1]
    exact hf.2 U hU U1 hU1 h1 l _ (hs U hU)
  obtain ⟨V, hV, hyV, hVU', hVU1⟩ := hgY.2.1 U' hU' U1 hU1 y hy hy1
  refine ⟨V, hV, hyV, hVU', ?_⟩
  have := hgY.2.2.2.1 U1 hU1 V hV hVU1 l _ hm1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_map_top] at this ⊢
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.pullbackGrading_unit_mem_weight {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X) :
    ∀ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St, Er.EE.presheaf.map (homOfLE le_top).op Er.w ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U (-(Er.r0 : ℤ)) := by
  rintro U ⟨U0, hU0⟩
  apply AddSubgroup.subset_closure
  refine ⟨U0, hU0, 1, 0, 1, by simp, ?_⟩
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.pullbackGrading_map_mem_weight_zero {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X) (T : Γ(X, ⊤)) :
    ∀ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St, Er.EE.presheaf.map (homOfLE le_top).op (q.appTop T) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U 0 := by
  rintro U ⟨U0, hU0⟩
  apply AddSubgroup.subset_closure
  refine ⟨U0, hU0, X.presheaf.map (homOfLE le_top).op T, 0, 0, by simp, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.map_app_map_top q T U0.1 U.1 hU0.le]
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
