import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.NormalizedTower.StageNormalization
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.StagesAreNormalizedBlowups
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsProper ((R.tower V).p i) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible V
  exact (h i).2.2.2.1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsReduced ((R.tower V).Y i) := by
  obtain ⟨_, _, _, h⟩ := R.tower_admissible V
  exact (h i).2.2.2.2.1

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_locallyOfFiniteType (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : LocallyOfFiniteType ((R.tower V).p i ≫ V.variety.s) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R V i
  have := V.variety.lft
  infer_instance

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_quasiCompact (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : QuasiCompact ((R.tower V).p i ≫ V.variety.s) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R V i
  have := V.variety.qc
  infer_instance

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : IsLocallyNoetherian ((R.tower V).Y i) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_locallyOfFiniteType R V i
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.tower V).p i ≫ V.variety.s)

variable [PerfectField k] (hNE : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizationExists.{u})

include hNE in
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.exists_stage_normalization (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : ∃ (N : Scheme.{u}) (ν : N ⟶ (R.tower V).Y i), _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization ν :=
  hNE k _ ((R.tower V).p i ≫ V.variety.s) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R V i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_locallyOfFiniteType R V i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_quasiCompact R V i)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : Scheme.{u} := Classical.choose (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.exists_stage_normalization R hNE V i)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization R hNE V i ⟶ (R.tower V).Y i :=
  Classical.choose (Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.exists_stage_normalization R hNE V i))

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ) : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V i) :=
  Classical.choose_spec (Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.exists_stage_normalization R hNE V i))

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : (R.tower V).Y 0 ≅ V.variety.X := @asIso _ _ _ _ ((R.tower V).p 0) (R.tower V).p_zero

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (d : ℕ → ℕ) : ℕ → V.variety.X.IdealSheafData
  | 0 => ⊤
  | 1 => ((R.tower V).c 0).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R V).inv
  | i + 2 => _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1) ≫ (R.tower V).p (i + 1)) (stageIdeal V d (i + 1))
      (((R.tower V).c (i + 1)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1))) (d (i + 1))

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_succ_succ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (d : ℕ → ℕ) (i : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE V d (i + 2) = _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1) ≫ (R.tower V).p (i + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE V d (i + 1))
      (((R.tower V).c (i + 1)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1))) (d (i + 1)) := rfl

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_congr (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {d d' : ℕ → ℕ} :
    ∀ i, (∀ m < i, d m = d' m) → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE V d i = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE V d' i
  | 0, _ => rfl
  | 1, _ => rfl
  | i + 2, h => by
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_succ_succ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_succ_succ, stageIdeal_congr V (i + 1) (fun m hm => h m (by omega)), h (i + 1) (by omega)]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_comap_smooth (hNU : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizationUnique.{u}) {V Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y V) (d : ℕ → ℕ) :
    ∀ i, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE V d i).comap b.morphism = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE Y d i
  | 0 => Scheme.IdealSheafData.comap_top _
  | 1 => by
      have hF := Classical.choose_spec (R.tower_pullback V Y b) 0
      have hw : R.stageMap b 0 ≫ (R.tower V).p 0 = (R.tower Y).p 0 ≫ b.morphism := hF.1.w
      have hc : (R.tower Y).c 0 = ((R.tower V).c 0).comap (R.stageMap b 0) := hF.2.2.2.1
      show (((R.tower V).c 0).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R V).inv).comap b.morphism = ((R.tower Y).c 0).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R Y).inv
      rw [hc, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact hw.symm
  | i + 2 => by
      have ih := stageIdeal_comap_smooth hNU b d (i + 1)
      have hF := Classical.choose_spec (R.tower_pullback V Y b) (i + 1)
      have hsq : IsPullback (R.stageMap b (i + 1)) ((R.tower Y).p (i + 1)) ((R.tower V).p (i + 1)) b.morphism := hF.1
      have hc : (R.tower Y).c (i + 1) = ((R.tower V).c (i + 1)).comap (R.stageMap b (i + 1)) := hF.2.2.2.1
      have := b.smooth
      have : Smooth (R.stageMap b (i + 1)) := MorphismProperty.of_isPullback (P := @Smooth) hsq.flip b.smooth
      have := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE V (i + 1)).1
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R V (i + 1)
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian R Y (i + 1)
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R Y (i + 1)
      have hP := (IsPullback.of_hasPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1)) (R.stageMap b (i + 1))).paste_vert hsq
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_succ_succ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_succ_succ]
      show (Scheme.IdealSheafData.map _ _).comap b.morphism = Scheme.IdealSheafData.map _ _
      rw [_root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_flat hP]
      obtain ⟨e, he⟩ := hNU _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE Y (i + 1)) (pullback.snd (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1)) (R.stageMap b (i + 1)))
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE Y (i + 1)) (_root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalization_pullback_of_smooth (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE V (i + 1)) (R.stageMap b (i + 1)))
      have he' : e.hom ≫ pullback.snd (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1)) (R.stageMap b (i + 1)) ≫ (R.tower Y).p (i + 1) =
          _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE Y (i + 1) ≫ (R.tower Y).p (i + 1) := by rw [← Category.assoc, he]
      rw [← _root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_iso e, he']
      congr 1
      have h1 : e.hom ≫ pullback.fst (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1)) (R.stageMap b (i + 1)) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1) =
          _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE Y (i + 1) ≫ R.stageMap b (i + 1) := by rw [pullback.condition, ← Category.assoc, he]
      have h2 : e.hom ≫ pullback.fst (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1)) (R.stageMap b (i + 1)) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE V (i + 1) ≫
          (R.tower V).p (i + 1) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE Y (i + 1) ≫ (R.tower Y).p (i + 1) ≫ b.morphism := by
        rw [← hsq.w]
        simpa only [Category.assoc] using h1 =≫ (R.tower V).p (i + 1)
      rw [← ih, hc]
      simp only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc]
      rw [h2, h1]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
