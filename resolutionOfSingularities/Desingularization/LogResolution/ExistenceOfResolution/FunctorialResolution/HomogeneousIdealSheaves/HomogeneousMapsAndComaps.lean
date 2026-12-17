import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightZeroNeighborhoods
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousMapsAndComaps
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

section
variable {X Y : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_comap {gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} (hgX : gX.IsGradedCover) (hgY : gY.IsGradedCover) {f : Y ⟶ X} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f)
    {K : X.IdealSheafData} (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal gX K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal gY (K.comap f) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_of_homogeneousComponent_mem hgY fun V hV t ht l => ?_
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.mem_ideal_of_local _ V _ fun y hy => ?_
  obtain ⟨U, hU, hyU⟩ := hgX.1 (f.base y)
  obtain ⟨V', hV', U', hU', hyV', hV'V, -, hV'U'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover hgX hgY hf hU hV y hyU hy
  refine ⟨V', hyV', hV'V, ?_⟩
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gY.wt V) (hgY.2.2.1 V hV).1 (hgY.2.2.1 V hV).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gY.wt V') (hgY.2.2.1 V' hV').1 (hgY.2.2.1 V' hV').2
  have hres : ∀ m, ∀ a ∈ gY.wt V m, (Y.presheaf.map (homOfLE hV'V).op).hom a ∈ gY.wt V' m :=
    fun m a ha => hgY.2.2.2.1 V hV V' hV' hV'V m a ha
  have e1 : Y.presheaf.map (homOfLE hV'V).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent gY hgY V hV t l) =
      (decompose (gY.wt V') (Y.presheaf.map (homOfLE hV'V).op t) l : Γ(Y, V'.1)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem (gY.wt V) (gY.wt V') _ hres t l).symm
  rw [e1]
  have ht' : Y.presheaf.map (homOfLE hV'V).op t ∈ (K.comap f).ideal V' := by
    have hle : V' ≤ V := hV'V
    rw [← (K.comap f).map_ideal hle]
    exact Ideal.mem_map_of_mem _ ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X Y f K U' V' hV'U'] at ht' ⊢
  have hH : (Ideal.map (f.appLE U'.1 V'.1 hV'U').hom (K.ideal U')).IsHomogeneous (gY.wt V') := by
    have heq : K.ideal U' = Ideal.span {s | s ∈ K.ideal U' ∧ ∃ l : ℤ, s ∈ gX.wt U' l} :=
      le_antisymm (hK U' hU') (Ideal.span_le.mpr fun s hs => hs.1)
    rw [heq, Ideal.map_span]
    refine Ideal.homogeneous_span (gY.wt V') _ ?_
    rintro _ ⟨s, ⟨-, m, hm⟩, rfl⟩
    exact ⟨m, hf.2 U' hU' V' hV' hV'U' m s hm⟩
  exact hH l ht'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.subschemeι_app_eq_zero (I : Y.IdealSheafData) (O : Y.Opens) (t : Γ(Y, O))
    (h : ∀ y ∈ O, ∃ V : Y.affineOpens, y ∈ V.1 ∧ ∃ hV : V.1 ≤ O,
      Y.presheaf.map (homOfLE hV).op t ∈ I.ideal V) :
    I.subschemeι.app O t = 0 := by
  refine TopCat.Presheaf.section_ext I.subscheme.sheaf _ _ _ fun z hz => ?_
  change I.subscheme.presheaf.germ _ z hz _ = I.subscheme.presheaf.germ _ z hz 0
  obtain ⟨V, hyV, hV, ht⟩ := h _ hz
  have h0 : I.subschemeι.app V.1 (Y.presheaf.map (homOfLE hV).op t) = 0 := by
    have : Y.presheaf.map (homOfLE hV).op t ∈ RingHom.ker (I.subschemeι.app V.1).hom := by
      rw [Scheme.IdealSheafData.ker_subschemeι_app]
      exact ht
    exact this
  rw [map_zero, ← Scheme.Hom.germ_stalkMap_apply I.subschemeι O z hz t,
    ← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hV) _ hyV t,
    Scheme.Hom.germ_stalkMap_apply I.subschemeι V.1 z hyV]
  erw [h0]
  exact map_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_map {gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} (hgX : gX.IsGradedCover) (hgY : gY.IsGradedCover) {f : Y ⟶ X} [QuasiCompact f]
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f) {I : Y.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal gY I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal gX (I.map f) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_of_homogeneousComponent_mem hgX fun U hU s hs l => ?_
  have hker : (I.map f).ideal U = RingHom.ker ((I.subschemeι ≫ f).app U.1).hom :=
    Scheme.Hom.ker_apply _ U
  have e : ∀ x, ((I.subschemeι ≫ f).app U.1).hom x =
      (I.subschemeι.app (f ⁻¹ᵁ U.1)).hom ((f.app U.1).hom x) :=
    fun x => rfl
  rw [hker, RingHom.mem_ker, e]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.subschemeι_app_eq_zero
  intro y hy
  obtain ⟨V0, hV0, hyV0⟩ := hgY.1 y
  obtain ⟨V, hV, U', hU', hyV, -, hU'U, hVU'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover hgX hgY hf hU hV0 y hy hyV0
  have hVU : V.1 ≤ f ⁻¹ᵁ U.1 := hVU'.trans (f.preimage_mono hU'U)
  refine ⟨V, hyV, hVU, ?_⟩
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX.wt U) (hgX.2.2.1 U hU).1 (hgX.2.2.1 U hU).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gY.wt V) (hgY.2.2.1 V hV).1 (hgY.2.2.1 V hV).2
  have hρ : ∀ m, ∀ a ∈ gX.wt U m, (f.appLE U.1 V.1 hVU).hom a ∈ gY.wt V m := by
    intro m a ha
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_map_apply f hU'U hVU' a]
    exact hf.2 U' hU' V hV hVU' m _ (hgX.2.2.2.1 U hU U' hU' hU'U m a ha)
  have hs' : f.appLE U.1 V.1 hVU s ∈ I.ideal V := by
    have h1 : f.appLE U.1 V.1 hVU s ∈ ((I.map f).comap f).ideal V := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X Y f (I.map f) U V hVU]
      exact Ideal.mem_map_of_mem _ hs
    exact Scheme.IdealSheafData.comap_map_le I f V h1
  have e1 : f.appLE U.1 V.1 hVU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent gX hgX U hU s l) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent gY hgY V hV (f.appLE U.1 V.1 hVU s) l :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem (gX.wt U) (gY.wt V) (f.appLE U.1 V.1 hVU).hom hρ s l).symm
  show f.appLE U.1 V.1 hVU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent gX hgX U hU s l) ∈ I.ideal V
  rw [e1]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent_mem hgY hI hV hs' l

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousMapsAndComaps
