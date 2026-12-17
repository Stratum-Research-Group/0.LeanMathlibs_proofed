import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.TowerExtension.ClosedPointFibres
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) :
    IsPullback (R.stageMap a i) ((R.tower W).p i) ((R.tower V).p i) a.morphism ∧
      (∀ h : (R.tower W).Y i ⟶ (R.tower V).Y i, h ≫ (R.tower V).p i = (R.tower W).p i ≫ a.morphism → h = R.stageMap a i) ∧
      (R.tower W).π i ≫ R.stageMap a i = R.stageMap a (i + 1) ≫ (R.tower V).π i ∧
      (R.tower W).c i = ((R.tower V).c i).comap (R.stageMap a i) ∧
      ∀ n, (R.tower W).B i n = R.stageMap a i ⁻¹' (R.tower V).B i n :=
  Classical.choose_spec (R.tower_pullback V W a) i

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) :
    IsPullback (R.stageMap a i) ((R.tower W).p i) ((R.tower V).p i) a.morphism := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a i).1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) : Smooth (R.stageMap a i) :=
  MorphismProperty.of_isPullback (P := @Smooth) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a i).flip a.smooth

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsProper ((R.tower V).p i) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible V
  exact (h i).2.2.2.1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isReduced_stage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsReduced ((R.tower V).Y i) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible V
  exact (h i).2.2.2.2.1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.locallyOfFiniteType_stage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : LocallyOfFiniteType ((R.tower V).p i ≫ V.variety.s) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R V i
  have := V.variety.lft
  infer_instance

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : IsNoetherian V.variety.X := by
  have := V.variety.lft
  have := V.variety.qc
  have : IsLocallyNoetherian V.variety.X := LocallyOfFiniteType.isLocallyNoetherian V.variety.s
  have : CompactSpace V.variety.X := QuasiCompact.compactSpace_of_compactSpace V.variety.s
  exact {}

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsLocallyNoetherian ((R.tower V).Y i) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.locallyOfFiniteType_stage R V i
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.tower V).p i ≫ V.variety.s)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.genericUnresolvedPoints_finite (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) : Set.Finite {ξ : V.variety.X | R.IsGenericUnresolvedPoint V ξ} := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hcl
  refine (hSf.biUnion fun t _ => (show ({ξ : V.variety.X | IsGenericPoint ξ t}).Subsingleton from
    fun x hx y hy => hx.eq hy).finite).subset ?_
  intro ξ hξ
  have hmem : ξ ∈ ⋃₀ S := hS ▸ hξ.1
  obtain ⟨t, ht, hξt⟩ := Set.mem_sUnion.mp hmem
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hηs : η ∈ R.unresolvedLocus V := by
    rw [hS]
    exact Set.mem_sUnion.mpr ⟨t, ht, hη.mem⟩
  have he : η = ξ := hξ.2 η hηs (hη.specializes hξt)
  subst he
  exact Set.mem_biUnion ht hη

variable (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageCenter_support_subset (hOK : J.IsAdmissible) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) ⊆ (R.tower V).p j ⁻¹' R.unresolvedLocus V := by
  have : Finite {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ} := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.genericUnresolvedPoints_finite R V hcl).to_subtype
  have := V.variety.separated
  have : QuasiSeparatedSpace V.variety.X := quasiSeparatedSpace_of_quasiSeparated V.variety.s
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter
  apply _root_.Desingularization.FunctorialResolution.TowerAppend.support_iInf_subset
  rintro ⟨ξ, hξ⟩
  dsimp only
  have hOKξ := (hOK V ξ hξ).1
  generalize (J V ξ hξ).center = I at hOKξ ⊢
  have : @QuasiCompact (R.localStage V ξ) _ (R.localStageToStage V ξ) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _).flip inferInstance
  have hq1 : QuasiCompact I.subschemeι := inferInstance
  have hqc := @quasiCompact_comp _ _ _ I.subschemeι (R.localStageToStage V ξ) hq1 this
  refine @_root_.Desingularization.FunctorialResolution.TowerAppend.support_ker_subset _ _ _ hqc _ (hcl.preimage ((R.tower V).p j).continuous) ?_
  rintro _ ⟨z, rfl⟩
  have hz : I.subschemeι z ∈ (I.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  rw [hOKξ] at hz
  have h2 := _root_.Desingularization.FunctorialResolution.TowerExtension.fst_eq_of_snd_eq_closedPoint ((R.tower V).p j) ξ (I.subschemeι z) hz
  show (R.tower V).p j (R.localStageToStage V ξ (I.subschemeι z)) ∈ R.unresolvedLocus V
  have h3 : (R.tower V).p j (R.localStageToStage V ξ (I.subschemeι z)) = ξ := h2
  rw [h3]
  exact hξ.1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.colors_exceptionalIndex_eq_empty {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X} {j' : ℕ} (hT : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V T j') :
    ∀ t i m, t ≤ i → T.B t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m) = ∅ := by
  obtain ⟨_, _, h0, h⟩ := hT
  intro t
  induction t with
  | zero =>
    intro i m _
    rw [h0]
    have : ¬ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m < s := by unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex; omega
    simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor, this]
  | succ t ih =>
    intro i m hti
    have hne : ∀ m', _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s t m' := by
      intro m' he
      unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex at he
      have := Nat.pair_eq_pair.mp (by omega : Nat.pair i m = Nat.pair t m')
      omega
    rw [(h t).2.2.2.2.2.2.2.2.2.1 _ hne, ih i m (by omega)]
    simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
