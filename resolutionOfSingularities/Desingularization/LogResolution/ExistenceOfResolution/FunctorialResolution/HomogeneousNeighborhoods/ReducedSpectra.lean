import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LaurentReducedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.ReducedSpectra
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.spec_reduced_and_char_ne_zero {n : ℕ} (R : Type u) [CommRing R] [hR : _root_.IsReduced R]
    (hnz : ∀ x : R, (n : R) * x = 0 → x = 0) :
    IsReduced (Spec (CommRingCat.of R)) ∧
      ∀ z : Spec (CommRingCat.of R), ((n : ℕ) : (Spec (CommRingCat.of R)).presheaf.stalk z) ≠ 0 := by
  have h1 : _root_.IsReduced (CommRingCat.of R) := hR
  refine ⟨inferInstance, fun z => ?_⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.natCast_stalk_ne_zero_of_nonZeroDivisor (isAffineOpen_top _) n (fun x hx => ?_) z trivial
  let E := Scheme.ΓSpecIso (CommRingCat.of R)
  have : E.hom x = 0 := hnz _ (by rw [← map_natCast E.hom.hom n, ← map_mul, hx, map_zero])
  rw [← CommRingCat.inv_hom_apply E x, this, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.spec_laurent_reduced_and_char_ne_zero {n : ℕ} {X' : Scheme.{u}} [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    {W : X'.Opens} (hW : IsAffineOpen W) :
    IsReduced (Spec (CommRingCat.of (AddMonoidAlgebra Γ(X', W) ℤ))) ∧
      ∀ z : Spec (CommRingCat.of (AddMonoidAlgebra Γ(X', W) ℤ)),
        ((n : ℕ) : (Spec (CommRingCat.of (AddMonoidAlgebra Γ(X', W) ℤ))).presheaf.stalk z) ≠ 0 :=
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_isReduced (A := Γ(X', W))
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.spec_reduced_and_char_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_eq_zero_of_natCast_mul n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.eq_zero_of_natCast_mul_eq_zero hW n hn))

variable {n : ℕ} {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.appLE_mem_weight_space (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a)
    (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a)) [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    {W : X.affineOpens} (hW : W ∈ gX.St) {US : S.affineOpens} (hUS : US ∈ gS.St) (hWa : W.1 ≤ a ⁻¹ᵁ US.1)
    {W'' : X'.affineOpens} (hW'' : W'' ∈ gX'.St) (hWe : W''.1 ≤ e ⁻¹ᵁ W.1) (hW''a : W''.1 ≤ (e ≫ a) ⁻¹ᵁ US.1)
    (l : ℤ) (s : Γ(X, W.1)) (hs : s ∈ gX.wt W l) : e.appLE W.1 W''.1 hWe s ∈ gX'.wt W'' l := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX.wt W) (hgX.2.2.1 W hW).1 (hgX.2.2.1 W hW).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX'.wt W'') (hgX'.2.2.1 W'' hW'').1 (hgX'.2.2.1 W'' hW'').2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gS.wt US) (hgS.2.2.1 US hUS).1 (hgS.2.2.1 US hUS).2
  let H := (e.appLE W.1 W''.1 hWe).hom
  let aW := (a.appLE US.1 W.1 hWa).hom
  let aE := ((e ≫ a).appLE US.1 W''.1 hW''a).hom
  have hHa : ∀ x, H (aW x) = aE x := fun x => by
    show (a.appLE US.1 W.1 hWa ≫ e.appLE W.1 W''.1 hWe) x = _
    rw [Scheme.Hom.appLE_comp_appLE]
  have gA : ∀ m x, x ∈ gS.wt US m → aW x ∈ gX.wt W m := fun m x hx => ha.2 US hUS W hW hWa m x hx
  have gE : ∀ m x, x ∈ gS.wt US m → aE x ∈ gX'.wt W'' m := fun m x hx => hea.2 US hUS W'' hW'' hW''a m x hx
  let g1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt W'')).comp H
  let g2 := (AddMonoidAlgebra.mapRingHom ℤ H).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt W))
  have h12a : ∀ x, g1 (aW x) = g2 (aW x) := by
    intro x
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt W'') (H (aW x)) = AddMonoidAlgebra.mapRingHom ℤ H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt W) (aW x))
    rw [hHa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_map (gS.wt US) (gX'.wt W'') aE gE x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_map (gS.wt US) (gX.wt W) aW gA x,
      ← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom ℤ H), ← AddMonoidAlgebra.mapRingHom_comp]
    congr 2
    exact RingHom.ext hHa |>.symm
  let C := CommRingCat.of (AddMonoidAlgebra Γ(X', W''.1) ℤ)
  have hb : (Spec.map (CommRingCat.ofHom g1) ≫ W.2.fromSpec) ≫ a = (Spec.map (CommRingCat.ofHom g2) ≫ W.2.fromSpec) ≫ a := by
    rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec a US.2 W.2 hWa,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => h12a x
  obtain ⟨hred, hnC⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.spec_laurent_reduced_and_char_ne_zero hn W''.2
  have hb12 := hmono (Spec C) _ _ hred hnC hb
  haveI : IsOpenImmersion W.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec W.2
  have h3 : Spec.map (CommRingCat.ofHom g1) = Spec.map (CommRingCat.ofHom g2) := (cancel_mono W.2.fromSpec).mp hb12
  have hg : g1 = g2 := by
    have := Spec.map_inj.mp h3
    exact congrArg CommRingCat.Hom.hom this
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.mem_of_coaction (gX'.wt W'')
  have := RingHom.congr_fun hg s
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt W'') (H s) = _
  change g1 s = _
  rw [this]
  show AddMonoidAlgebra.mapRingHom ℤ H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt W) s) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem (gX.wt W) hs, AddMonoidAlgebra.mapRingHom_single]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.ReducedSpectra
