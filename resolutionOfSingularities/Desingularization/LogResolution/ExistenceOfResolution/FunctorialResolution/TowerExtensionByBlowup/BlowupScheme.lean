import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.ExtensionLevels
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyNoetherian_spec_int : IsLocallyNoetherian (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isReduced_towerLevel (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsReduced ((R.T V).Y j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isProper_towerStructureMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsProper ((R.T V).p j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.locallyOfFiniteType_towerLevel (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : LocallyOfFiniteType ((R.T V).p j ≫ V.s) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isProper_towerStructureMap R V
  have := V.lft
  infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsNoetherian V.X := by
  have := V.lft
  have := V.qc
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyNoetherian_spec_int.{u}
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  exact {}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerLevelVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := (R.T V).Y j
  s := (R.T V).p j ≫ V.s
  reduced := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isReduced_towerLevel R V
  separated := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isProper_towerStructureMap R V; have := V.separated; infer_instance
  lft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.locallyOfFiniteType_towerLevel R V
  qc := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isProper_towerStructureMap R V; have := V.qc; infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isClosed_singularLocus (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsClosed (R.singularImage V) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isProper_towerStructureMap R V
  have hc : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j)) := (hRO (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.towerLevelVariety R V)).isClosed_compl
  exact ((R.T V).p j).isClosedMap _ hc

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.finite_generic_points_singularLocus (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Set.Finite {ξ : V.X | R.IsGenericSingular V ξ} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isNoetherian_intVariety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isClosed_singularLocus R hRO V)
  refine (hSf.biUnion fun t _ => (show ({ξ : V.X | IsGenericPoint ξ t}).Subsingleton from
    fun x hx y hy => hx.eq hy).finite).subset ?_
  intro ξ hξ
  have hmem : ξ ∈ ⋃₀ S := hS ▸ hξ.1
  obtain ⟨t, ht, hξt⟩ := Set.mem_sUnion.mp hmem
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hηs : η ∈ R.singularImage V := by
    rw [hS]
    exact Set.mem_sUnion.mpr ⟨t, ht, hη.mem⟩
  have he : η = ξ := hξ.2 η hηs (hη.specializes hξt)
  subst he
  exact Set.mem_biUnion ht hη

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.singularLocus_subset_nonRegularLocus (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : R.singularImage V ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X := by
  rintro _ ⟨y, hy, rfl⟩
  show ¬ _
  intro hreg
  obtain ⟨Rg, hR, hall⟩ := R.ok V
  exact hy (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_of_isIso_restrict _ Rg (hall j).2.2.2.2.2.2 y ((hR _).2 hreg) hreg)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isClosed_nonRegularLocus (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X) :=
  (hRO V).isClosed_compl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.map_fst_eq_of_snd_eq_closedPoint {Y X : Scheme.{u}} (p : Y ⟶ X) (x : X) (w : ↥(pullback p (X.fromSpecStalk x)))
    (hw : pullback.snd p (X.fromSpecStalk x) w = IsLocalRing.closedPoint (X.presheaf.stalk x)) :
    p (pullback.fst p (X.fromSpecStalk x) w) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hw, Scheme.fromSpecStalk_closedPoint]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_center_subset_preimage_nonRegularLocus (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hOK : J.IsAdmissible) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support : Set ((R.T V).Y j)) ⊆ (R.T V).p j ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X := by
  have : Finite {ξ : V.X // R.IsGenericSingular V ξ} := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.finite_generic_points_singularLocus R hRO V).to_subtype
  have := V.separated
  have : QuasiSeparatedSpace V.X := quasiSeparatedSpace_of_quasiSeparated V.s
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_iInf_subset
  rintro ⟨ξ, hξ⟩
  dsimp only
  have hOKξ := (hOK V ξ hξ).1
  generalize J V ξ hξ = I at hOKξ ⊢
  have : @QuasiCompact (R.localScheme V ξ) _ (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _).flip inferInstance
  have hq1 : QuasiCompact I.subschemeι := inferInstance
  have hqc := @quasiCompact_comp _ _ _ I.subschemeι (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) hq1 this
  refine @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_ker_subset_of_range_subset _ _ _ hqc _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isClosed_nonRegularLocus hRO V).preimage ((R.T V).p j).continuous) ?_
  rintro _ ⟨z, rfl⟩
  have hz : I.subschemeι z ∈ (I.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  have hcl : pullback.snd ((R.T V).p j) (V.X.fromSpecStalk ξ) (I.subschemeι z) =
      IsLocalRing.closedPoint (V.X.presheaf.stalk ξ) := hOKξ hz
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.map_fst_eq_of_snd_eq_closedPoint ((R.T V).p j) ξ (I.subschemeι z) hcl
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.singularLocus_subset_nonRegularLocus R V hξ.1
  rw [← h2] at key
  exact key

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isNowhereDense_support_center (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hOK : J.IsAdmissible) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsNowhereDense ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support : Set ((R.T V).Y j)) := by
  obtain ⟨Rg, hR, hall⟩ := R.ok V
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).support.isClosed.isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
  refine (hall j).2.2.2.2.2.1.mono ?_
  intro y hy hys
  exact absurd ((hR _).1 hy) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_center_subset_preimage_nonRegularLocus R J hRO hOK V hys)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupAlong_center (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : ∃ (Y : Scheme.{u}) (π : Y ⟶ (R.T V).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) :=
  _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Scheme.{u} := Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupAlong_center R J V)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V ⟶ (R.T V).Y j := Classical.choose (Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupAlong_center R J V))

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) := Classical.choose_spec (Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.exists_blowupAlong_center R J V))

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J V)

variable {R J}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {i : ℕ} (h : i ≤ j) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).p i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ (R.T V).p i :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_le _ h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_above (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {i : ℕ} (h : ¬ i ≤ j) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).p i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ≫ (R.T V).p j := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_not_le _ h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_below (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {i : ℕ} (h : i < j) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).π i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ (R.T V).π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h.le).inv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_below _ h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_at (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).π j = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ j + 1 ≤ j)).hom ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe le_rfl).inv :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_self _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_proj_above (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {i : ℕ} (h : j < i) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).π i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ i + 1 ≤ j)).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega)).inv :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_above _ h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_below (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {i : ℕ} (h : i < j) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).c i = ((R.T V).c i).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h.le).hom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_below _ h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_at (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).c j = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe le_rfl).hom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_self _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_above (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {i : ℕ} (h : j < i) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).c i = ⊤ := by
  rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V).c i = _ from _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_above _ h, Scheme.IdealSheafData.comap_top]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyNoetherian_towerLevel (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian ((R.T V).Y j) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.locallyOfFiniteType_towerLevel R V
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyNoetherian_spec_int.{u}
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.T V).p j ≫ V.s)

variable (R J)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowup_proper_reduced_dense_isIso (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupReducedAndDense.{u}) (hOK : J.IsAdmissible) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (Rg : V.X.Opens)
    (hR : ∀ x : V.X, x ∈ Rg ↔ IsRegularLocalRing (V.X.presheaf.stalk x)) :
    IsProper (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ≫ (R.T V).p j) ∧ IsReduced (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V) ∧
      Dense (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ≫ (R.T V).p j) ⁻¹ᵁ Rg : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V).Opens) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V)) ∧
      IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ≫ (R.T V).p j) ∣_ Rg) := by
  obtain ⟨Rg', hR', hall⟩ := R.ok V
  have hRR : Rg' = Rg := SetLike.ext fun x => (hR' x).trans (hR x).symm
  subst hRR
  obtain ⟨-, -, -, hpr, hred, hd, hiso⟩ := hall j
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyNoetherian_towerLevel (R := R) V
  have hbp : IsProper (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V) := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J V)
  have hbr := hBR _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J V) hred
  refine ⟨inferInstance, hbr.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.dense_preimage_of_isBlowupAlong (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J V) hbr.2 hd, ?_⟩
  rw [morphismRestrict_comp]
  have h1 : IsIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupProj R J V ∣_ ((R.T V).p j ⁻¹ᵁ Rg')) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isIso_restrict_of_disjoint_support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_blowupScheme R J V) _
      (fun y hy hys => absurd ((hR' _).1 hy) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_center_subset_preimage_nonRegularLocus R J hRO hOK V hys))
  exact IsIso.comp_isIso' h1 hiso

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isResolutionTower_extendedTower (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) (hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupReducedAndDense.{u}) (hOK : J.IsAdmissible) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsResolutionTower V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower R J V) (j + 1) := by
  obtain ⟨Rg, hR, hall⟩ := R.ok V
  refine ⟨Rg, hR, fun i => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨hs, hnd, -, hpr, hred, hd, hiso⟩ := hall i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.resolution_conditions_of_iso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h.le) _ Rg _ _ hs hnd hpr hred hd hiso
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V h.le, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_below V h]
    exact ⟨a1, a2, fun hi => absurd hi (by omega), a3, a4, a5, a6⟩
  · subst h
    obtain ⟨-, -, -, hpr, hred, hd, hiso⟩ := hall i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.resolution_conditions_of_iso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe le_rfl) _ Rg _ _
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_center_subset_preimage_nonRegularLocus R J hRO hOK V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isNowhereDense_support_center R J hRO hOK V) hpr hred hd hiso
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_le V le_rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_at V]
    exact ⟨a1, a2, fun hi => absurd hi (by omega), a3, a4, a5, a6⟩
  · obtain ⟨q1, q2, q3, q4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowup_proper_reduced_dense_isIso R J hRO hBR hOK V Rg hR
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.resolution_conditions_of_iso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ i ≤ j)) _ Rg
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X) (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.blowupScheme R J V).IdealSheafData)
      (by simp [Scheme.IdealSheafData.support_top]) (by simp [Scheme.IdealSheafData.support_top]) q1 q2 q3 q4
    rw [Scheme.IdealSheafData.comap_top] at a1 a2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_structureMap_above V (by omega : ¬ i ≤ j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extendedTower_center_above V h]
    exact ⟨a1, a2, fun _ => rfl, a3, a4, a5, a6⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupScheme
