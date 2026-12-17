import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.ReducedResolutionConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.OpenRegularLocus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ProjectiveVarietyModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormula
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingQuotient
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
universe u
namespace IrreducibleComponents

variable {X : Scheme.{u}}

theorem eq_of_mem_irreducibleComponents_of_isRegularLocalRing {C D : Set X} (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (x : X) (hxC : x ∈ C) (hxD : x ∈ D) (hr : IsRegularLocalRing (X.presheaf.stalk x)) : C = D := by
  have : IsDomain (X.presheaf.stalk x) := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.IntegrallyClosedOfRegularModelPoint.IsRegularLocalRing.isDomain _
  have hS : IsIrreducible {y : X | y ⤳ x} := by
    rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  have key : ∀ {E : Set X}, E ∈ irreducibleComponents X → x ∈ E → E = closure {y : X | y ⤳ x} := by
    intro E hE hxE
    have hEc : IsClosed E := isClosed_of_mem_irreducibleComponents E hE
    have hEi : IsIrreducible E := hE.1
    have hgen := IsIrreducible.closure_genericPoint hEi hEc
    have h1 : E ⊆ closure {y : X | y ⤳ x} := by
      have hη : hEi.genericPoint ⤳ x := by
        rw [specializes_iff_mem_closure, hgen]; exact hxE
      rw [← hgen]
      exact closure_mono (Set.singleton_subset_iff.mpr hη)
    exact le_antisymm h1 (hE.2 hS.closure h1)
  rw [key hC hxC, key hD hxD]

theorem isIso_stalkMap_of_subset_support [IsReduced X] (I : X.IdealSheafData) (U : X.Opens) (hU : (U : Set X) ⊆ I.support)
    (y : I.subscheme) (hy : I.subschemeι y ∈ U) : IsIso (I.subschemeι.stalkMap y) := by
  have : Surjective (I.subschemeι ∣_ U) := by
    constructor
    intro x
    obtain ⟨y', hy'⟩ : x.1 ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hU x.2
    have hm : y' ∈ I.subschemeι ⁻¹ᵁ U := by
      show I.subschemeι y' ∈ U
      rw [hy']; exact x.2
    exact ⟨⟨y', hm⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hy')⟩
  have : IsClosedImmersion (I.subschemeι ∣_ U) := inferInstance
  have := isIso_of_isClosedImmersion_of_surjective (I.subschemeι ∣_ U)
  have hO : IsOpenImmersion ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι) := by
    rw [← morphismRestrict_ι]; infer_instance
  have h1 := (IsOpenImmersion.iff_isIso_stalkMap.mp hO).2 ⟨y, hy⟩
  have h2 := Scheme.Hom.stalkMap_comp (I.subschemeι ⁻¹ᵁ U).ι I.subschemeι ⟨y, hy⟩
  rw [h2] at h1
  have : IsIso ((I.subschemeι ⁻¹ᵁ U).ι.stalkMap ⟨y, hy⟩) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this h1

theorem isRegularLocalRing_stalk_iff_of_isIso_stalkMap (I : X.IdealSheafData) (y : I.subscheme) (h : IsIso (I.subschemeι.stalkMap y)) :
    IsRegularLocalRing (X.presheaf.stalk (I.subschemeι y)) ↔ IsRegularLocalRing (I.subscheme.presheaf.stalk y) := by
  let e := (asIso (I.subschemeι.stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e, fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩

variable (k : Type u) [Field k]

theorem isIntegral_components_and_isRegularLocalRing_iff [Desingularization.LogResolution.FFiniteCharPos k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsReduced X] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (m : ℕ) (Z : Fin m → Closeds X)
    (hZ : ∀ i, (Z i : Set X) ∈ irreducibleComponents X) (hinj : ∀ i j, (Z i : Set X) = Z j → i = j)
    (hcov : ∀ x : X, ∃ i, x ∈ Z i) :
    (∀ i, IsIntegral (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme) ∧
    (⨅ i, Scheme.IdealSheafData.vanishingIdeal (Z i)) = ⊥ ∧ (∀ x : X, ∃ i, x ∈ Z i) ∧
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    ∀ i (y : (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme),
      (IsRegularLocalRing (X.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y)) ↔
        (IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.presheaf.stalk y) ∧
          ∀ j ≠ i, (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y ∉ Z j)) := by
  set q : Fin m → X.IdealSheafData := fun i => Scheme.IdealSheafData.vanishingIdeal (Z i) with hq
  have hsupp : ∀ i, ((q i).support : Set X) = Z i := fun i =>
    Scheme.IdealSheafData.coe_support_vanishingIdeal (Z i)
  have hrange : ∀ i, Set.range (q i).subschemeι = Z i := fun i => by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
  have hint : ∀ i, IsIntegral (q i).subscheme := by
    intro i
    have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal X (Z i)
    have hirr : IsIrreducible ((q i).support : Set X) := by rw [hsupp]; exact (hZ i).1
    have : IrreducibleSpace (q i).subscheme := Subtype.irreducibleSpace hirr
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have hbot : (⨅ i, q i) = ⊥ := by
    have htop : (⨆ i, Z i) = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨i, hi⟩ := hcov x
      exact SetLike.le_def.1 (le_iSup Z i) hi
    rw [hq, ← Scheme.IdealSheafData.vanishingIdeal_iSup, htop, Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.nilradical_eq_bot]
  let U : Fin m → X.Opens := fun i => ⟨(⋃ j, ⋃ (_ : j ≠ i), (Z j : Set X))ᶜ,
    isOpen_compl_iff.2 (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (Z j).isClosed)⟩
  have memU : ∀ i x, x ∈ U i ↔ ∀ j ≠ i, x ∉ Z j := fun i x => by
    show x ∈ (⋃ j, ⋃ (_ : j ≠ i), (Z j : Set X))ᶜ ↔ _
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun h j hj hx => h j hj hx, fun h j hj hx => h j hj hx⟩
  have hUsub : ∀ i, (U i : Set X) ⊆ Z i := by
    intro i x hx
    obtain ⟨j, hj⟩ := hcov x
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj ((memU i x).1 hx j hji)
  have hI : ∀ i (y : (q i).subscheme), (IsRegularLocalRing (X.presheaf.stalk ((q i).subschemeι y)) ↔
      (IsRegularLocalRing ((q i).subscheme.presheaf.stalk y) ∧ ∀ j ≠ i, (q i).subschemeι y ∉ Z j)) := by
    intro i y
    have hyZ : (q i).subschemeι y ∈ Z i := (hrange i).subset ⟨y, rfl⟩
    have hsub : (U i : Set X) ⊆ (q i).support := by rw [hsupp]; exact hUsub i
    constructor
    · intro hr
      have hnot : ∀ j ≠ i, (q i).subschemeι y ∉ Z j := fun j hj hm =>
        hj (hinj j i (eq_of_mem_irreducibleComponents_of_isRegularLocalRing (hZ j) (hZ i) _ hm hyZ hr))
      exact ⟨(isRegularLocalRing_stalk_iff_of_isIso_stalkMap _ y (isIso_stalkMap_of_subset_support (q i) (U i) hsub y ((memU i _).2 hnot))).1 hr, hnot⟩
    · rintro ⟨hr, hnot⟩
      exact (isRegularLocalRing_stalk_iff_of_isIso_stalkMap _ y (isIso_stalkMap_of_subset_support (q i) (U i) hsub y ((memU i _).2 hnot))).2 hr
  have hRi : ∀ i, IsOpen {y : (q i).subscheme | IsRegularLocalRing ((q i).subscheme.presheaf.stalk y)} := by
    intro i
    have := hint i
    let fi := (q i).subschemeι ≫ f
    let _ : Algebra k (q i).subscheme.functionField := (Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.InitialFrames.baseFieldToFunctionField fi).toAlgebra
    exact Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.isOpenRegularLocus_of_dimensionFormula k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.dimensionFormula k) _ _ (Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.InitialFrames.modelOfStructureMorphism fi)
  have hopen : IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨y, rfl⟩ : x ∈ Set.range (q i).subschemeι := by rw [hrange i]; exact hi
    obtain ⟨hry, hnot⟩ := (hI i y).1 hx
    obtain ⟨W, hW, hWpre⟩ := (q i).subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1 (hRi i)
    refine ⟨W ∩ U i, ?_, hW.inter (U i).2, ?_, (memU i _).2 hnot⟩
    · rintro x' ⟨hxW, hxU⟩
      obtain ⟨y', rfl⟩ : x' ∈ Set.range (q i).subschemeι := by rw [hrange i]; exact hUsub i hxU
      have hy' : y' ∈ (q i).subschemeι ⁻¹' W := hxW
      rw [hWpre] at hy'
      exact (hI i y').2 ⟨hy', (memU i _).1 hxU⟩
    · have hy : y ∈ {y : (q i).subscheme | IsRegularLocalRing ((q i).subscheme.presheaf.stalk y)} := hry
      rw [← hWpre] at hy
      exact hy
  have hdense : Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
    rw [dense_iff_inter_open]
    rintro V hV ⟨x, hxV⟩
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨y, rfl⟩ : x ∈ Set.range (q i).subschemeι := by rw [hrange i]; exact hi
    have := hint i
    let g := genericPoint (q i).subscheme
    have hreg : IsRegularLocalRing ((q i).subscheme.presheaf.stalk g) := by
      show IsRegularLocalRing (q i).subscheme.functionField
      infer_instance
    have hgV : (q i).subschemeι g ∈ V :=
      ((genericPoint_specializes y).map (q i).subschemeι.continuous).mem_open hV hxV
    have hnot : ∀ j ≠ i, (q i).subschemeι g ∉ Z j := by
      intro j hj hm
      have hsub : (Z i : Set X) ⊆ Z j := by
        intro z hz
        obtain ⟨y', rfl⟩ : z ∈ Set.range (q i).subschemeι := by rw [hrange i]; exact hz
        exact ((genericPoint_specializes y').map (q i).subschemeι.continuous).mem_closed (Z j).isClosed hm
      exact hj (hinj j i (le_antisymm ((hZ i).2 (hZ j).1 hsub) hsub))
    exact ⟨_, hgV, (hI i g).2 ⟨hreg, hnot⟩⟩
  exact ⟨hint, hbot, hcov, hopen, hdense, fun i y => hI i y⟩

end IrreducibleComponents

open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.IrreducibleComponents in
theorem irreducibleComponentsRegularLocus (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : IrreducibleComponentsRegularLocus k := by
  intro X f _ _ _ _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have : Finite (irreducibleComponents X) := hfin.to_subtype
  let e := (Finite.equivFin (irreducibleComponents X)).symm
  let Z : Fin (Nat.card (irreducibleComponents X)) → Closeds X := fun i =>
    ⟨(e i).1, isClosed_of_mem_irreducibleComponents _ (e i).2⟩
  have hZ : ∀ i, (Z i : Set X) ∈ irreducibleComponents X := fun i => (e i).2
  have hinj : ∀ i j, (Z i : Set X) = Z j → i = j := fun i j h => e.injective (Subtype.ext h)
  have hcov : ∀ x : X, ∃ i, x ∈ Z i := by
    intro x
    obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
    refine ⟨e.symm ⟨C, hC⟩, ?_⟩
    show x ∈ ((e (e.symm ⟨C, hC⟩)).1 : Set X)
    rw [Equiv.apply_symm_apply]
    exact hxC rfl
  exact ⟨_, Z, isIntegral_components_and_isRegularLocalRing_iff k X f _ Z hZ hinj hcov⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
