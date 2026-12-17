import Desingularization.FunctorialResolution.NormalizedTower.StageNormalization
import Desingularization.FunctorialResolution.ResolutionHypotheses
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.NormalizedTower

open Ingredients

section

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma iso_inv_hom_apply {X Y : Scheme.{u}} (e : X ≅ Y) (y : X) : e.inv (e.hom y) = y := by
  simp

lemma iso_hom_inv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  simp

lemma support_first_ideal_eq_nonRegularLocus (hj : 0 < j) (W : Desingularization.Functorial.Variety k) :
    (((R.T W).center 0).comap (stageZeroIso R W).inv).support = Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme := by
  have he : (stageZeroIso R W).hom = (R.T W).toBase 0 := rfl
  obtain ⟨U, -, hU⟩ := R.2 W
  ext x
  rw [Scheme.IdealSheafData.support_comap]
  change (stageZeroIso R W).inv x ∈ ((R.T W).center 0).support ↔ x ∈ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme
  constructor
  · intro hx
    have h1 := (hU 0).1 hx
    rw [Set.mem_preimage, ← he, iso_hom_inv_apply] at h1
    exact h1
  · intro hx
    obtain ⟨y, hy, rfl⟩ := R.4 W hj hx
    rw [← he, iso_inv_hom_apply]
    exact hy

private lemma dense_of_dense_preimage_stageZero (W : Desingularization.Functorial.Variety k) (U : W.scheme.Opens)
    (hU : Dense (((R.T W).toBase 0 ⁻¹ᵁ U : ((R.T W).stage 0).Opens) : Set ((R.T W).stage 0))) : Dense (U : Set W.scheme) := by
  have he : (stageZeroIso R W).hom = (R.T W).toBase 0 := rfl
  have hsurj : Function.Surjective ((R.T W).toBase 0).base := fun y =>
    ⟨(stageZeroIso R W).inv y, by rw [← he]; exact iso_hom_inv_apply (stageZeroIso R W) y⟩
  have himg := (hsurj.denseRange).dense_image ((R.T W).toBase 0).continuous hU
  rwa [TopologicalSpace.Opens.map_coe, Set.image_preimage_eq _ hsurj] at himg

include R in
private lemma exists_dense_regular_open (W : Desingularization.Functorial.Variety k) :
    ∃ U : W.scheme.Opens, Dense (U : Set W.scheme) ∧
      Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme = (U : Set W.scheme)ᶜ := by
  obtain ⟨U, hUreg, hU⟩ := R.2 W
  refine ⟨U, dense_of_dense_preimage_stageZero R W U (hU 0).2.2.2.2.2.1, ?_⟩
  ext x
  change ¬ IsRegularLocalRing (W.scheme.presheaf.stalk x) ↔ x ∉ U
  rw [hUreg]

include R in
lemma isNowhereDense_nonRegularLocus (hj : 0 < j) (W : Desingularization.Functorial.Variety k) : IsNowhereDense (Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme) := by
  obtain ⟨U, hU, heq⟩ := exists_dense_regular_open R W
  rw [heq]
  exact (isClosed_isNowhereDense_iff_compl.mpr ⟨by simpa using U.isOpen, by simpa using hU⟩).2

include R in
lemma isClosed_nonRegularLocus (hj : 0 < j) (W : Desingularization.Functorial.Variety k) : IsClosed (Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme) := by
  obtain ⟨U, -, heq⟩ := exists_dense_regular_open R W
  rw [heq]
  exact U.isOpen.isClosed_compl

lemma projection_surjective (hj : 0 < j) (W : Desingularization.Functorial.Variety k) (n : ℕ) : Function.Surjective ((R.T W).toBase n).base := by
  obtain ⟨U, hUreg, hU⟩ := R.2 W
  have hUd : Dense (U : Set W.scheme) := dense_of_dense_preimage_stageZero R W U (hU 0).2.2.2.2.2.1
  haveI : IsIso ((R.T W).toBase n ∣_ U) := (hU n).2.2.2.2.2.2
  haveI : IsProper ((R.T W).toBase n) := (hU n).2.2.2.1
  have hcl : IsClosed (Set.range ((R.T W).toBase n).base) := ((R.T W).toBase n).isClosedMap.isClosed_range
  have hsub : (U : Set W.scheme) ⊆ Set.range ((R.T W).toBase n).base := fun y hy => by
    obtain ⟨x, -, hx⟩ := Composition.exists_preimage_of_isIso_restrict ((R.T W).toBase n) U hy
    exact ⟨x, hx⟩
  have hr : Set.range ((R.T W).toBase n).base = Set.univ := by
    rw [← hcl.closure_eq]
    exact (hUd.mono hsub).closure_eq
  exact Set.range_eq_univ.mp hr

lemma stalk_normal_of_not_mem_nonRegularLocus (W : Desingularization.Functorial.Variety k) (x : W.scheme) (hx : x ∉ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme) :
    IsDomain (W.scheme.presheaf.stalk x) ∧ IsIntegrallyClosed (W.scheme.presheaf.stalk x) := by
  have hreg : IsRegularLocalRing (W.scheme.presheaf.stalk x) := Classical.not_not.mp hx
  exact ⟨inferInstance, Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩

variable [PerfectField k] (hNE : NormalizationExists.{u})

theorem exists_isNormalizedBlowup_stage (hNB : NormalizedBlowupComp.{u}) (hBE : NormalizedBlowupExists.{u}) (hNU : NormalizationUnique.{u}) (hNBl : NormalizedBlowupOfNormalization.{u})
    (hj : 0 < j) (W : Desingularization.Functorial.Variety k) : ∀ m : ℕ, ∃ d : ℕ → ℕ,
      IsNormalizedBlowup (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1)) (stageIdeal R hNE W d (m + 1)) ∧
      ((stageIdeal R hNE W d (m + 1)).support : Set W.scheme) = Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus W.scheme := by
  obtain ⟨U₀, -, hU₀⟩ := R.2 W
  haveI : IsNoetherian W.scheme := by
    haveI := W.5
    haveI := W.6
    haveI : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
    haveI : CompactSpace W.scheme := QuasiCompact.compactSpace_of_compactSpace W.structureMap
    exact {}
  haveI : IsReduced W.scheme := W.3
  intro m
  induction m with
  | zero =>
    refine ⟨fun _ => 0, ?_, support_first_ideal_eq_nonRegularLocus R hj W⟩
    have he : (stageZeroIso R W).hom = (R.T W).toBase 0 := rfl
    have hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong ((R.T W).blowupMap 0 ≫ (stageZeroIso R W).hom)
        (((R.T W).center 0).comap (stageZeroIso R W).inv) := by
      apply isBlowup_comp_iso
      rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
      exact (R.T W).isBlowup 0
    have h := isNormalizedBlowup_of_isNormalization hb (isNormalization_stageNormalizationMap R hNE W 1)
    rw [he, (R.T W).blowupMap_comp_toBase 0] at h
    exact h
  | succ m ih =>
    obtain ⟨d, hd, hsupp⟩ := ih
    have hν₁ := isNormalization_stageNormalizationMap R hNE W (m + 1)
    have hν₂ := isNormalization_stageNormalizationMap R hNE W (m + 1 + 1)
    haveI : IsFinite (stageNormalizationMap R hNE W (m + 1)) := hν₁.1
    haveI : IsProper ((R.T W).toBase (m + 1)) := stage_isProper R W (m + 1)
    haveI : IsLocallyNoetherian ((R.T W).stage (m + 1)) := stage_isLocallyNoetherian R W (m + 1)
    haveI : IsReduced ((R.T W).stage (m + 1)) := stage_isReduced R W (m + 1)
    haveI : IsLocallyNoetherian ((R.T W).stage (m + 1 + 1)) := stage_isLocallyNoetherian R W (m + 1 + 1)
    haveI : IsReduced ((R.T W).stage (m + 1 + 1)) := stage_isReduced R W (m + 1 + 1)
    haveI : LocallyOfFiniteType ((R.T W).toBase (m + 1) ≫ W.structureMap) := stage_locallyOfFiniteType R W (m + 1)
    haveI : QuasiCompact ((R.T W).toBase (m + 1) ≫ W.structureMap) := stage_quasiCompact R W (m + 1)
    have hc := hU₀ (m + 1)
    have hcnd : IsNowhereDense (((R.T W).center (m + 1)).support : Set ((R.T W).stage (m + 1))) := hc.2.1
    have hJnd : IsNowhereDense ((((R.T W).center (m + 1)).comap (stageNormalizationMap R hNE W (m + 1))).support :
        Set (stageNormalization R hNE W (m + 1))) := by
      obtain ⟨V, -, hVi, hVd⟩ := hν₁.2.2
      haveI := hVi
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
      exact isNowhereDense_preimage_of_isIso_restrict _ V hVd ((R.T W).center (m + 1)).support.isClosed hcnd
    have hN₁red : IsReduced (stageNormalization R hNE W (m + 1)) :=
      IntegralClosurePowers.isReduced_of_isNormalScheme hν₁.2.1
    obtain ⟨W₂, π₂, hπ₂⟩ := hBE k (stageNormalization R hNE W (m + 1))
      (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1) ≫ W.structureMap) hN₁red inferInstance
      inferInstance _ hJnd
    obtain ⟨ν', hν'b, hν'⟩ := hNBl _ _ _ _ (stageNormalizationMap R hNE W (m + 1)) ((R.T W).center (m + 1))
      ((R.T W).blowupMap (m + 1)) π₂ hν₁ hcnd ((R.T W).isBlowup (m + 1)) hπ₂
    obtain ⟨e, he⟩ := hNU _ _ _ ν' (stageNormalizationMap R hNE W (m + 1 + 1)) hν' hν₂
    have hInd : IsNowhereDense ((stageIdeal R hNE W d (m + 1)).support : Set W.scheme) := by
      rw [hsupp]
      exact isNowhereDense_nonRegularLocus R hj W
    have hnorm : ∀ x ∉ (stageIdeal R hNE W d (m + 1)).support,
        IsDomain (W.scheme.presheaf.stalk x) ∧ IsIntegrallyClosed (W.scheme.presheaf.stalk x) := by
      intro x hx
      apply stalk_normal_of_not_mem_nonRegularLocus
      rw [← hsupp]
      exact hx
    have hJsub : ((((R.T W).center (m + 1)).comap (stageNormalizationMap R hNE W (m + 1))).support :
        Set (stageNormalization R hNE W (m + 1))) ⊆
        ((stageIdeal R hNE W d (m + 1)).comap (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1))).support := by
      intro y hy
      rw [SetLike.mem_coe, Scheme.IdealSheafData.support_comap] at hy
      rw [SetLike.mem_coe, Scheme.IdealSheafData.support_comap]
      change (stageNormalizationMap R hNE W (m + 1)).base y ∈ ((R.T W).center (m + 1)).support at hy
      change (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1)).base y ∈ (stageIdeal R hNE W d (m + 1)).support
      rw [← SetLike.mem_coe, hsupp, Scheme.Hom.comp_apply]
      exact hc.1 hy
    obtain ⟨d₀, hd₀⟩ := hNB W.scheme _ _ (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1)) π₂
      (stageIdeal R hNE W d (m + 1)) _ hInd hJnd hnorm hJsub hd hπ₂
    have hD : max d₀ 1 ≠ 0 := Nat.one_le_iff_ne_zero.mp (le_max_right d₀ 1)
    let d' : ℕ → ℕ := fun i => if i = m + 1 then max d₀ 1 else d i
    have hcongr : stageIdeal R hNE W d' (m + 1) = stageIdeal R hNE W d (m + 1) := by
      refine stageIdeal_congr R hNE W (m + 1) (fun i hi => ?_)
      show (if i = m + 1 then max d₀ 1 else d i) = d i
      exact if_neg (by omega)
    have hd'1 : d' (m + 1) = max d₀ 1 := if_pos rfl
    have hideal : stageIdeal R hNE W d' (m + 1 + 1) =
        Composition.composedIdeal (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1))
          (stageIdeal R hNE W d (m + 1)) (((R.T W).center (m + 1)).comap (stageNormalizationMap R hNE W (m + 1)))
          (max d₀ 1) := by
      show stageIdeal R hNE W d' (m + 2) = _
      rw [stageIdeal_succ_succ, hcongr, hd'1]
    refine ⟨d', ?_, ?_⟩
    · rw [hideal]
      have h := hd₀ (max d₀ 1) (le_max_left _ _)
      have hcomp : π₂ ≫ stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1) =
          e.hom ≫ stageNormalizationMap R hNE W (m + 1 + 1) ≫ (R.T W).toBase (m + 1 + 1) := by
        rw [← Category.assoc, ← hν'b, Category.assoc, (R.T W).blowupMap_comp_toBase (m + 1), ← he, Category.assoc]
      rw [hcomp] at h
      have h2 := isNormalizedBlowup_iso_comp e.symm h
      rw [Iso.symm_hom, Iso.inv_hom_id_assoc] at h2
      exact h2
    · rw [hideal]
      apply Set.Subset.antisymm
      · intro x hx
        rw [← hsupp]
        exact Composition.support_composedIdeal_subset _ _ _ hJsub (max d₀ 1) hx
      · intro x hx
        have hsurj : Function.Surjective (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1)).base := by
          intro x
          obtain ⟨y, rfl⟩ := projection_surjective R hj W (m + 1) x
          obtain ⟨z, rfl⟩ := surjective_of_isNormalization hν₁ y
          exact ⟨z, by rw [Scheme.Hom.comp_apply]⟩
        obtain ⟨w, rfl⟩ := hsurj x
        have hwK : w ∈ ((((stageIdeal R hNE W d (m + 1)).comap (stageNormalizationMap R hNE W (m + 1) ≫
            (R.T W).toBase (m + 1))) ^ (max d₀ 1) * ((R.T W).center (m + 1)).comap
            (stageNormalizationMap R hNE W (m + 1))).support : Set (stageNormalization R hNE W (m + 1))) := by
          rw [Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_pow _ _ hD,
            TopologicalSpace.Closeds.coe_sup]
          left
          rw [SetLike.mem_coe, Scheme.IdealSheafData.support_comap]
          change (stageNormalizationMap R hNE W (m + 1) ≫ (R.T W).toBase (m + 1)).base w ∈
            (stageIdeal R hNE W d (m + 1)).support
          rw [← SetLike.mem_coe, hsupp]
          exact hx
        rw [← Scheme.IdealSheafData.range_subschemeι] at hwK
        obtain ⟨z, hz⟩ := hwK
        exact Scheme.Hom.range_subset_ker_support _ ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩

end

lemma equivOfIsAffine_comap {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : Y ⟶ X) (A : X.IdealSheafData) :
    Scheme.IdealSheafData.equivOfIsAffine (A.comap f) =
      (Scheme.IdealSheafData.equivOfIsAffine A).map f.appTop.hom := by
  conv_lhs => rw [← Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply A]
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply, Scheme.IdealSheafData.comap_ofIdealTop,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.apply_symm_apply]

end Desingularization.FunctorialResolution.NormalizedTower

namespace Desingularization.FunctorialResolution

open Ingredients NormalizedTower

theorem normalizedBlowup_exists_of_normalization_exists (hNE : NormalizationExists.{u}) : NormalizedBlowupExists.{u} := by
  intro k _ _ X s hred hlft hqc I hI
  obtain ⟨B, b, hb⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X I
  haveI := hlft
  haveI := hqc
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  haveI : LocallyOfFiniteType b := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  haveI : QuasiCompact b := Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf hb
  have hBred : IsReduced B := (isReduced_of_isBlowup X B b I hb hred).1
  obtain ⟨N, ν, hν⟩ := hNE k B (b ≫ s) hBred inferInstance inferInstance
  exact ⟨N, ν ≫ b, isNormalizedBlowup_of_isNormalization hb hν⟩

theorem tower_stages_normalizedBlowups_of (hNB : NormalizedBlowupComp.{u}) (hNE : NormalizationExists.{u}) (hNU : NormalizationUnique.{u}) (hNBl : NormalizedBlowupOfNormalization.{u}) :
    ExistsCanonicalNormalizedTowerCenter.{u} := by
  have hBE := normalizedBlowup_exists_of_normalization_exists hNE
  intro k _ _ p _ _ j R W hW
  haveI := hW
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨⊤, ?_, ?_⟩
    · have hν := isNormalization_stageNormalizationMap R hNE W 0
      refine ⟨_, stageNormalizationMap R hNE W 0, hν.1, hν.2.1, hν.2.2, ?_⟩
      have h := isNormalizedBlowup_of_isNormalization (TowerAppend.isBlowup_iso_top (stageZeroIso R W)) hν
      have htop : Scheme.IdealSheafData.ofIdealTop (⊤ : Ideal Γ(W.scheme, ⊤)) = ⊤ := by
        rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_top]
      rw [htop]
      exact h
    · intro Y hY b₁ b₂
      simp only [Ideal.map_top]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    obtain ⟨d, hd, -⟩ := exists_isNormalizedBlowup_stage R hNE hNB hBE hNU hNBl hj W m
    refine ⟨Scheme.IdealSheafData.equivOfIsAffine (stageIdeal R hNE W d (m + 1)), ?_, ?_⟩
    · have hν := isNormalization_stageNormalizationMap R hNE W (m + 1)
      refine ⟨_, stageNormalizationMap R hNE W (m + 1), hν.1, hν.2.1, hν.2.2, ?_⟩
      rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.symm_apply_apply]
      exact hd
    · intro Y hY b₁ b₂
      haveI := hY
      rw [← equivOfIsAffine_comap, ← equivOfIsAffine_comap, stageIdeal_comap_smooth R hNE hNU b₁ d,
        stageIdeal_comap_smooth R hNE hNU b₂ d]

end Desingularization.FunctorialResolution
