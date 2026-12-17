import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowup (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : ∃ (Y : Scheme.{u}) (π : Y ⟶ (R.tower V).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) :=
  _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Scheme.{u} := Classical.choose (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowup R J V)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V ⟶ (R.tower V).Y j := Classical.choose (Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowup R J V))

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) :=
  Classical.choose_spec (Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exists_blowup R J V))

abbrev _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X :=
  _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendTower (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_subset_nonNormalCrossings (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) (hsb : R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) ⊆ (R.tower V).p j ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V :=
  (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageCenter_support_subset R J hOK V hcl).trans (Set.preimage_mono hsb)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_subset_boundary (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) (hsc : R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) ⊆ (R.tower V).p j ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V :=
  (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageCenter_support_subset R J hOK V hcl).trans (Set.preimage_mono hsc)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_isNowhereDense (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) (hsc : R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V) :
    IsNowhereDense ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  obtain ⟨G, hG, -, hall⟩ := R.tower_admissible V
  rw [(_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed.isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
  refine (hall j).2.2.2.2.2.1.mono ?_
  intro y hy hys
  have h1 : (R.tower V).p j y ∈ (G : Set V.variety.X) := hy
  rw [hG] at h1
  exact h1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_subset_boundary R J hOK V hcl hsc hys)

variable {R J}

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exceptionalImage_subset (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) (m : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColorImage R J V π m ⊆ π ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  rintro b ⟨ξ, h, e, φ, hφ, he, rfl⟩
  have h3 := (hOK V ξ h).2.2.2.1
  have he' : e ∈ ⋃ m, (J V ξ h).exceptional m := Set.mem_iUnion.mpr ⟨m, he⟩
  rw [h3] at he'
  have he3 : (J V ξ h).proj e ∈ (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ)).support : Set (R.localStage V ξ)) := by
    rw [h2 V ξ h]; exact he'
  rw [Scheme.IdealSheafData.support_comap] at he3
  show π (φ e) ∈ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j))
  rw [← Scheme.Hom.comp_apply, hφ, Scheme.Hom.comp_apply]
  exact he3

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.newColor_subset (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) (m : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π m ⊆ π ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) :=
  closure_minimal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.exceptionalImage_subset h2 hOK V π m) ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed.preimage π.continuous)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.restrictedColor_subset (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor R J V π ⊆ π ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) :=
  closure_minimal Set.sdiff_subset ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed.preimage π.continuous)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_exceptionalIndex_subset (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ),
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center) (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}}
    (π : Bl ⟶ (R.tower V).Y j) (m : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m) ⊆ π ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  cases m with
  | zero => rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_residual]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.restrictedColor_subset V π
  | succ m => rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.newColor_subset h2 hOK V π m

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.iUnion_extendedColors_eq (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ),
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center) (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}}
    (π : Bl ⟶ (R.tower V).Y j) :
    (⋃ m, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m)) = π ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) := by
  refine subset_antisymm (Set.iUnion_subset fun m => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_exceptionalIndex_subset h2 hOK V π m) fun x hx => ?_
  by_cases hm : ∃ m, x ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π m
  · obtain ⟨m, hm⟩ := hm
    exact Set.mem_iUnion.mpr ⟨m + 1, by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional]; exact hm⟩
  · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_residual]
    refine subset_closure ⟨hx, ?_⟩
    simp only [Set.mem_iUnion, not_exists] at hm ⊢
    exact hm

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isClosed_extendedColors (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {Bl : Scheme.{u}} (π : Bl ⟶ (R.tower V).Y j) (n : ℕ) :
    IsClosed (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π n) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.residualColor _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet
  split_ifs <;> exact isClosed_closure

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_nonempty_finite (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) {Bl : Scheme.{u}}
    (π : Bl ⟶ (R.tower V).Y j) : {n | (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V π n).Nonempty}.Finite := by
  obtain ⟨_, _, _, hall⟩ := R.tower_admissible V
  have hfin := (hall j).2.2.2.2.2.2.2.2.1
  have hg := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.genericUnresolvedPoints_finite R V hcl
  have hE : (⋃ ξ, ⋃ (h : ξ ∈ {ξ : V.variety.X | R.IsGenericUnresolvedPoint V ξ}), {m | ((J V ξ h).exceptional m).Nonempty}).Finite :=
    hg.biUnion' fun ξ h => (hOK V ξ h).2.2.1
  refine ((hfin.union (Set.finite_singleton (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j 0))).union
    (hE.image fun m => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j (m + 1))).subset ?_
  intro n hn
  by_cases he : ∃ m, n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m
  · obtain ⟨m, rfl⟩ := he
    cases m with
    | zero => exact Or.inl (Or.inr rfl)
    | succ m =>
      right
      refine ⟨m, ?_, rfl⟩
      have hn' : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V π m).Nonempty := by rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_exceptional]; exact hn
      obtain ⟨b, ξ, h, e, φ, -, hem, -⟩ := closure_nonempty_iff.mp hn'
      exact Set.mem_iUnion₂.mpr ⟨ξ, h, ⟨e, hem⟩⟩
  · push Not at he
    left; left
    have hn' := hn
    rw [Set.mem_ofPred_eq, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform R J V π n (fun m h => he m h), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet, closure_nonempty_iff] at hn'
    obtain ⟨b, hb, -⟩ := hn'
    exact ⟨_, hb⟩

variable (R J)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowup_properties (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) (hsc : R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V)
    (G : V.variety.X.Opens) (hG : (G : Set V.variety.X) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V)ᶜ) :
    IsProper (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j) ∧ IsReduced (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) ∧
      Dense (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j) ⁻¹ᵁ G : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V).Opens) : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V)) ∧
      IsIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j) ∣_ G) := by
  obtain ⟨G', hG', -, hall⟩ := R.tower_admissible V
  have hGG : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
  subst hGG
  obtain ⟨-, -, -, hpr, hred, hd, hiso, -⟩ := hall j
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage R V j
  have hbp : IsProper (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V)
  have hbr := _root_.Desingularization.FunctorialResolution.isReduced_of_isBlowup _ _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V) hred
  refine ⟨inferInstance, hbr.1, _root_.Desingularization.FunctorialResolution.TowerAppend.dense_preimage_of_isBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V) hbr.2 hd, ?_⟩
  rw [morphismRestrict_comp]
  have h1 : IsIso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ∣_ ((R.tower V).p j ⁻¹ᵁ G')) := by
    refine _root_.Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V) _ (fun y hy hys => ?_)
    have h1 : (R.tower V).p j y ∈ (G' : Set V.variety.X) := hy
    rw [hG'] at h1
    exact h1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.stageCenter_support_subset_boundary R J hOK V hcl hsc hys)
  exact IsIso.comp_isIso' h1 hiso

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
