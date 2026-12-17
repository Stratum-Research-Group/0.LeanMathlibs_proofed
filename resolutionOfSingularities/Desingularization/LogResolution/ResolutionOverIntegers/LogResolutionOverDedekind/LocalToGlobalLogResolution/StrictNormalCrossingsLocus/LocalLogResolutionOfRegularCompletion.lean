import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.ClosedFiberOfCompletion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.LocalCompletionClosedFiber

theorem localLogResolutionOfRegularCompletion_of_localStrictNormalCrossings (hLL : LocalLogResolutionOfLocalStrictNormalCrossingsResolution.{u}) (hEx : ExistsIrreducibleComponentList.{u}) (hCS : StrictNormalCrossingsFamilyIffOfIrreducibleComponents.{u}) (hI : StrictNormalCrossingsAtIffOfIsIsoStalkMap.{u})
    (hD : StrictNormalCrossingsFamilyRegularBaseChange.{u}) (hR : MapMaximalIdealCompletionAndResidueSurjective.{u}) : LocalLogResolutionOfRegularCompletion.{u} := by
  intro A _ _ _ hreg hLL'
  apply hLL A
  intro S b I hb hred B hsing hint hFB hE hsnc
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion A) := (CohenStructureAndGRings.completionIsNoetherianComplete A).1
  have : Module.Flat A (CohenStructureAndGRings.LocalCompletion A) := hreg.1
  have : LocallyOfFiniteType b := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : IsNoetherian S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hb
  have : IsReduced S := hred
  have hA : (algebraMap A (CohenStructureAndGRings.LocalCompletion A)).toAlgebra = (inferInstance : Algebra A (CohenStructureAndGRings.LocalCompletion A)) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  set F : Set S := closedFiber b with hFdef
  have hFc : IsClosed F := isClosed_closedFiber b
  have hintF : interior F = ∅ := Set.eq_empty_of_subset_empty ((interior_mono hFB).trans hint.subset)
  obtain ⟨q, V, hV⟩ := hEx S B
  have hVB : ∀ j, (V j : Set S) ⊆ B := fun j => hV.2.1 ▸ Set.subset_iUnion (fun j => (V j : Set S)) j
  let D : Fin q → TopologicalSpace.Closeds S := fun j => ⟨closure ((V j : Set S) \ F), isClosed_closure⟩
  have hDV : ∀ j, (D j : Set S) ⊆ V j := fun j => closure_minimal Set.sdiff_subset (V j).2
  have hDeq : ∀ j (x : S), x ∈ V j → x ∉ F → D j = V j := fun j x hx hxF =>
    TopologicalSpace.Closeds.ext (closure_diff_eq_of_isIrreducible (V j).2 (hV.1 j) hFc hx hxF)
  have hDoff : ∀ x : S, x ∉ F → IsStrictNormalCrossingsFamilyAt S D x := by
    intro x hxF
    refine isStrictNormalCrossingsFamilyAt_of_eq_on_mem V D x (fun j => ⟨fun h => hDV j h, fun h => ?_⟩) (fun j h => hDeq j x h hxF)
      ((hCS S B q V hV x).2 (hsnc x hxF))
    rw [hDeq j x h hxF]; exact h
  have hDD : ∀ j, closure ((D j : Set S) \ F) = D j := fun j =>
    le_antisymm (closure_minimal Set.sdiff_subset (D j).2)
      (show closure ((V j : Set S) \ F) ⊆ _ from closure_mono fun x hx => ⟨subset_closure hx, hx.2⟩)
  have hpb : IsPullback (pullback.fst b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) (pullback.snd b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) b
      (Spec.map (CommRingCat.ofHom (algebraMap A (CohenStructureAndGRings.LocalCompletion A)))) := IsPullback.of_hasPullback _ _
  have hgs : Surjective (pullback.fst b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) := inferInstance
  have hgf : Flat (pullback.fst b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) := RegularBaseChange.flat_of_isPullback (algebraMap A (CohenStructureAndGRings.LocalCompletion A))
    (by rw [hA]; exact hreg.1) hpb
  have hbh : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) (I.comap (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) :=
    BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hb _
  have hredh : IsReduced (pullback b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A))) :=
    RegularBaseChange.isReduced_of_isPullback (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) (by rw [hA]; exact hreg.1) (by rw [hA]; exact hreg.2) hpb
  set g := pullback.fst b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A)) with hg
  set bh := pullback.snd b (CohenStructureAndGRings.specMap A (CohenStructureAndGRings.LocalCompletion A)) with hbhd
  have hFh : closedFiber bh = g.base ⁻¹' F := closedFiber_localCompletion_eq_preimage hR A b g bh hpb.w
  have hinth : interior (closedFiber bh) = ∅ := by
    rw [hFh]; exact MaximalIrreducibleSubsets.interior_preimage_eq_empty g (Flat.generalizingMap g) F hFc hintF
  have hcl : ∀ j, closure (((preimageCloseds g (D j) : TopologicalSpace.Closeds _) : Set _) \ closedFiber bh) =
      preimageCloseds g (D j) := by
    intro j
    rw [hFh]
    show closure (g.base ⁻¹' (D j : Set S) \ g.base ⁻¹' F) = g.base ⁻¹' (D j : Set S)
    rw [← Set.preimage_sdiff]
    have := ClosurePreimage.preimage_closure_diff_eq_closure_preimage (A := (D j : Set S)) (B := F) g.base g.base.hom.continuous
      (Flat.generalizingMap g) (D j).2 hFc
    rw [hDD j] at this
    exact this.symm
  have hlsnc : ∀ y, y ∉ closedFiber bh → IsStrictNormalCrossingsFamilyAt _ (fun j => preimageCloseds g (D j)) y := fun y hy =>
    (hD A (CohenStructureAndGRings.LocalCompletion A) hreg S _ b g bh hpb inferInstance q D y).2 (hDoff _ (by rw [hFh] at hy; exact hy))
  obtain ⟨Kh, Wh, πh, hKh, hπh, hconc⟩ := hLL' _ bh _ hbh hredh hinth q (fun j => preimageCloseds g (D j)) hcl hlsnc
  obtain ⟨K, hK⟩ := CohenStructureAndGRings.idealSheafDescendsAlongCompletion A S b Kh hKh
  have hKF : (K.support : Set S) ⊆ closedFiber b := by
    intro x hx
    obtain ⟨y, rfl⟩ := hgs.surj x
    have hy : y ∈ (Kh.support : Set _) := by
      rw [← hK, Scheme.IdealSheafData.support_comap]; exact hx
    have := hKh hy
    rw [hFh] at this
    exact this
  obtain ⟨W, c, hc⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf S K
  refine ⟨K, W, c, hKF, hc, ?_⟩
  have : LocallyOfFiniteType c := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hc
  have : IsNoetherian W := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hc
  have hbl' : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd c g) Kh := by
    rw [← hK]; exact BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hc g
  obtain ⟨q', Vv, -, hVun, hVl⟩ := normalCrossingsStrictTransformsBlowupInvariant _ Kh _ _ πh (pullback.snd c g) hπh hbl' (closedFiber bh) _ hconc
  have hsa : Surjective (pullback.fst c g) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback c g).flip hgs
  set a := pullback.fst c g with ha
  set bb := pullback.snd c g with hbb
  have hsqW : IsPullback a (bb ≫ bh) (c ≫ b) (Spec.map (CommRingCat.ofHom (algebraMap A (CohenStructureAndGRings.LocalCompletion A)))) :=
    (IsPullback.of_hasPullback c g).paste_vert hpb
  have hcond : ∀ v, c.base (a.base v) = g.base (bb.base v) := fun v => by
    rw [ha, hbb, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨hWbij, hWcl⟩ := RegularBaseChange.bijOn_closedFiber_and_isClosed_image (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) (maximalIdeal A) (hR A).1 (hR A).2 hsqW
  have hWfib : ∀ v, a.base v ∈ fiberOver (c ≫ b) (maximalIdeal A) ↔
      (bb ≫ bh).base v = closedPoint (CohenStructureAndGRings.LocalCompletion A) := fun v =>
    RegularBaseChange.mem_fiberOver_iff_eq_closedPoint (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) (maximalIdeal A) (hR A).1 (c ≫ b) a (bb ≫ bh) hsqW.w v
  have hVF : ∀ j, (Vv j : Set _) ⊆ (bb ≫ bh).base ⁻¹' {closedPoint (CohenStructureAndGRings.LocalCompletion A)} := by
    intro j v hv
    have hv' : v ∈ bb.base ⁻¹' closedFiber bh := by rw [← hVun]; exact Set.mem_iUnion.mpr ⟨j, hv⟩
    show (bb ≫ bh).base v = closedPoint _
    rw [Scheme.Hom.comp_apply]; exact hv'
  let LV : Fin q' → TopologicalSpace.Closeds W := fun j => ⟨a.base '' Vv j, hWcl _ (hVF j) (Vv j).2⟩
  let LS : Fin q → TopologicalSpace.Closeds W := fun i => strictTransform c F (D i)
  let L : Fin (q' + q) → TopologicalSpace.Closeds W := Fin.append LV LS
  have hPreimageCloseds : ∀ j, preimageCloseds a (LV j) = Vv j := by
    intro j
    apply TopologicalSpace.Closeds.ext
    show a.base ⁻¹' (a.base '' (Vv j : Set _)) = (Vv j : Set _)
    ext v
    constructor
    · rintro ⟨v', hv', hav⟩
      have h1 : a.base v ∈ fiberOver (c ≫ b) (maximalIdeal A) := hav ▸ (hWfib v').mpr (hVF j hv')
      have hvF : v ∈ (bb ≫ bh).base ⁻¹' {closedPoint (CohenStructureAndGRings.LocalCompletion A)} := (hWfib v).mp h1
      rw [← hWbij.injOn (hVF j hv') hvF hav]; exact hv'
    · intro hv; exact ⟨v, hv, rfl⟩
  have hLpre : (fun k => preimageCloseds a (L k)) = Fin.append Vv (strictTransforms bb (closedFiber bh) (fun j => preimageCloseds g (D j))) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · simp only [L, Fin.append_left]; exact hPreimageCloseds j
    · simp only [L, Fin.append_right, LS, strictTransforms]
      rw [hFh]
      exact preimageCloseds_strictTransform_pullback c g ⟨F, hFc⟩ (D i)
  have hmemL : ∀ x, x ∈ (⋃ k, (L k : Set W)) ↔ (∃ j, x ∈ (LV j : Set W)) ∨ ∃ i, x ∈ (LS i : Set W) := by
    intro x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      induction k using Fin.addCases with
      | left j => left; exact ⟨j, by simpa [L] using hk⟩
      | right i => right; exact ⟨i, by simpa [L] using hk⟩
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd q j, by simpa [L] using hj⟩
      · exact ⟨Fin.natAdd q' i, by simpa [L] using hi⟩
  have hunion : (⋃ k, (L k : Set W)) = c.base ⁻¹' (B : Set S) := by
    ext x
    rw [hmemL]
    constructor
    · rintro (⟨j, v, hv, rfl⟩ | ⟨i, hi⟩)
      · have hv' : v ∈ bb.base ⁻¹' closedFiber bh := by rw [← hVun]; exact Set.mem_iUnion.mpr ⟨j, hv⟩
        rw [hFh] at hv'
        show c.base (a.base v) ∈ (B : Set S)
        rw [hcond]; exact hFB hv'
      · have hsub : closure (c.base ⁻¹' ((D i : Set S) \ F)) ⊆ c.base ⁻¹' (B : Set S) :=
          closure_minimal (fun x hx => hVB i (hDV i hx.1)) (B.2.preimage c.base.hom.continuous)
        exact hsub hi
    · intro hx
      by_cases hxF : c.base x ∈ F
      · left
        obtain ⟨v, rfl⟩ := hsa.surj x
        have hvF : bb.base v ∈ closedFiber bh := by
          rw [hFh]; show g.base (bb.base v) ∈ F; rw [← hcond]; exact hxF
        have hv : v ∈ ⋃ j, (Vv j : Set _) := by rw [hVun]; exact hvF
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        exact ⟨j, v, hj, rfl⟩
      · right
        have hxB : c.base x ∈ ⋃ j, (V j : Set S) := by rw [hV.2.1]; exact hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxB
        exact ⟨i, subset_closure ⟨subset_closure ⟨hi, hxF⟩, hxF⟩⟩
  intro w
  obtain ⟨w', rfl⟩ := hsa.surj w
  have hlW' : IsStrictNormalCrossingsFamilyAt (pullback c g) (fun k => preimageCloseds a (L k)) w' := by rw [hLpre]; exact hVl w'
  have hlW : IsStrictNormalCrossingsFamilyAt W L (a.base w') :=
    (hD A (CohenStructureAndGRings.LocalCompletion A) hreg W (pullback c g) (c ≫ b) a (bb ≫ bh) hsqW inferInstance _ L w').1 hlW'
  have hU : ((preimageCloseds c B : TopologicalSpace.Closeds W) : Set W) ∩ ((⊤ : W.Opens) : Set W) =
      (⋃ k, (L k : Set W)) ∩ ((⊤ : W.Opens) : Set W) := by
    rw [hunion]; rfl
  exact normalCrossingsAtOfFamilyAt W (preimageCloseds c B) L (a.base w') hlW ⟨⊤, trivial, hU⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
