import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneousIdealProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightSubgroups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

section
variable {X Y : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_basicOpen_homogeneous_le (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {U0 W : X.affineOpens} (hU0 : U0 ∈ g.St) (hW : W ∈ g.St)
    (hWU : W.1 ≤ U0.1) (y : X) (hy : y ∈ W.1) :
    ∃ (l : ℤ) (s : Γ(X, U0.1)), s ∈ g.wt U0 l ∧ y ∈ X.basicOpen s ∧ X.basicOpen s ≤ W.1 := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U0) (hg.2.2.1 U0 hU0).1 (hg.2.2.1 U0 hU0).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  have hρ : ∀ m a, a ∈ g.wt U0 m → (X.presheaf.map (homOfLE hWU).op).hom a ∈ g.wt W m :=
    fun m a ha => hg.2.2.2.1 U0 hU0 W hW hWU m a ha
  have hyP : y ∈ U0.1 := hWU hy
  let P0 := U0.2.primeIdealOf ⟨y, hyP⟩
  have hPx : U0.2.fromSpec P0 = y := U0.2.fromSpec_primeIdealOf _
  have hImg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage U0.2 W.2 hWU P0).mp (hPx ▸ hy)
  obtain ⟨l, s, hs, hsP, hD⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_in_image (g.wt U0) (g.wt W) _ hρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.hasLocalSections_restrict U0.2 W.2 hWU) P0.asIdeal hImg
  refine ⟨l, s, hs, ?_, ?_⟩
  · rw [← hPx]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff U0.2 s P0).mpr hsP
  · intro z hz
    have hzP : z ∈ U0.1 := X.basicOpen_le s hz
    have hPz : U0.2.fromSpec (U0.2.primeIdealOf ⟨z, hzP⟩) = z := U0.2.fromSpec_primeIdealOf ⟨z, hzP⟩
    rw [← hPz] at hz ⊢
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage U0.2 W.2 hWU _).mpr
      (hD _ (PrimeSpectrum.isPrime _) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff U0.2 s _).mp hz))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover {gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} (hgX : gX.IsGradedCover) (hgY : gY.IsGradedCover) {f : Y ⟶ X} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f)
    {U : X.affineOpens} (hU : U ∈ gX.St) {V0 : Y.affineOpens} (hV0 : V0 ∈ gY.St) (y : Y) (hyU : f.base y ∈ U.1)
    (hyV : y ∈ V0.1) :
    ∃ V ∈ gY.St, ∃ U' ∈ gX.St, y ∈ V.1 ∧ V.1 ≤ V0.1 ∧ U'.1 ≤ U.1 ∧ V.1 ≤ f ⁻¹ᵁ U'.1 := by
  obtain ⟨V1, hV1, U1, hU1, hyV1, hV1U1⟩ := hf.1 y
  obtain ⟨W, hW, hyW, hWU, hWU1⟩ := hgX.2.1 U hU U1 hU1 (f.base y) hyU (hV1U1 hyV1)
  obtain ⟨l, s, hs, hys, hsW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_basicOpen_homogeneous_le gX hgX hU1 hW hWU1 (f.base y) hyW
  obtain ⟨V2, hV2, hyV2, hV21, hV20⟩ := hgY.2.1 V1 hV1 V0 hV0 y hyV1 hyV
  have hV2U1 : V2.1 ≤ f ⁻¹ᵁ U1.1 := hV21.trans hV1U1
  have ht : Y.presheaf.map (homOfLE hV2U1).op (f.app U1.1 s) ∈ gY.wt V2 l := hf.2 U1 hU1 V2 hV2 hV2U1 l s hs
  have hb : Y.basicOpen (Y.presheaf.map (homOfLE hV2U1).op (f.app U1.1 s)) = V2.1 ⊓ f ⁻¹ᵁ (X.basicOpen s) :=
    Scheme.basicOpen_appLE f V2.1 U1.1 hV2U1 s
  refine ⟨Y.affineBasicOpen (Y.presheaf.map (homOfLE hV2U1).op (f.app U1.1 s)), hgY.2.2.2.2 V2 hV2 l _ ht,
    X.affineBasicOpen s, hgX.2.2.2.2 U1 hU1 l s hs, ?_, ?_, ?_, ?_⟩
  · show y ∈ Y.basicOpen _
    rw [hb]; exact ⟨hyV2, hys⟩
  · show Y.basicOpen _ ≤ V0.1
    rw [hb]; exact inf_le_left.trans hV20
  · exact hsW.trans hWU
  · show Y.basicOpen _ ≤ f ⁻¹ᵁ (X.basicOpen s)
    rw [hb]; exact inf_le_right

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.mem_ideal_of_local (I : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U.1))
    (h : ∀ x ∈ U.1, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ hV : V.1 ≤ U.1,
      X.presheaf.map (homOfLE hV).op s ∈ I.ideal V) : s ∈ I.ideal U := by
  rw [U.2.mem_ideal_iff]
  intro x hx
  obtain ⟨V, hxV, hV, hs⟩ := h x hx
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hV) x hxV s]
  have hVU : V ≤ U := hV
  have := Ideal.mem_map_of_mem (X.presheaf.germ V.1 x hxV).hom hs
  rw [← I.map_ideal hVU, Ideal.map_map, ← CommRingCat.hom_comp] at this
  erw [X.presheaf.germ_res] at this
  exact this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) (U : X.affineOpens) (hU : U ∈ g.St) (s : Γ(X, U.1)) (l : ℤ) :
    Γ(X, U.1) :=
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hg.2.2.1 U hU).1 (hg.2.2.1 U hU).2
  (decompose (g.wt U) s l : Γ(X, U.1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent_mem {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} (hg : g.IsGradedCover) {I : X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) {U : X.affineOpens}
    (hU : U ∈ g.St) {s : Γ(X, U.1)} (hs : s ∈ I.ideal U) (l : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent g hg U hU s l ∈ I.ideal U := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hg.2.2.1 U hU).1 (hg.2.2.1 U hU).2
  have heq : I.ideal U = Ideal.span {s | s ∈ I.ideal U ∧ ∃ l : ℤ, s ∈ g.wt U l} :=
    le_antisymm (hI U hU) (Ideal.span_le.mpr fun s hs => hs.1)
  have hH : (I.ideal U).IsHomogeneous (g.wt U) := by
    rw [heq]
    refine Ideal.homogeneous_span (g.wt U) _ ?_
    rintro s ⟨-, l, hl⟩
    exact ⟨l, hl⟩
  exact hH l hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_of_homogeneousComponent_mem {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} (hg : g.IsGradedCover) {I : X.IdealSheafData}
    (h : ∀ U (hU : U ∈ g.St), ∀ s ∈ I.ideal U, ∀ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.homogeneousComponent g hg U hU s l ∈ I.ideal U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I := by
  intro U hU s hs
  classical
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hg.2.2.1 U hU).1 (hg.2.2.1 U hU).2
  rw [← DirectSum.sum_support_decompose (g.wt U) s]
  refine Ideal.sum_mem _ fun j _ => Ideal.subset_span ⟨h U hU s hs j, j, SetLike.coe_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_pow (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {I : X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_one g hg
  | succ n ih => rw [pow_succ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_mul g hg ih hI

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
