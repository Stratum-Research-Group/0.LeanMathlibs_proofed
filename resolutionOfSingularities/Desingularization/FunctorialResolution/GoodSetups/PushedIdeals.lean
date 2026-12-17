import Desingularization.FunctorialResolution.BlowupIdealPullback.PushedColumns
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.NormalizationExistence.ExistenceAndUniqueness
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.NormalizedTower.StageNormalization
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothPullback.SmoothReduction
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.PushedIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ}

private lemma comap_idealSheaf_of_normalization (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) {W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) {N : Scheme.{u}}
    (ν : N ⟶ (R.tower W).Y j) (hν : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization ν) (I : W.variety.X.IdealSheafData) (n d : ℕ) :
    (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal (ν ≫ (R.tower W).p j) I (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j n)) d).comap b.morphism =
      _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ≫ (R.tower Y).p j) (I.comap b.morphism)
        (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ⁻¹' (R.tower Y).B j n)) d := by
  have hsq : IsPullback (R.stageMap b j) ((R.tower Y).p j) ((R.tower W).p j) b.morphism := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R b j
  have := b.smooth
  have : Smooth (R.stageMap b j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.smooth_stageMap R b j
  have := hν.1
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R W j
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian R Y j
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R Y j
  have hP := (IsPullback.of_hasPullback ν (R.stageMap b j)).paste_vert hsq
  show (Scheme.IdealSheafData.map _ _).comap b.morphism = Scheme.IdealSheafData.map _ _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_flat hP]
  obtain ⟨e, he⟩ := _root_.Desingularization.FunctorialResolution.normalization_unique _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j) (pullback.snd ν (R.stageMap b j))
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j) (_root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalization_pullback_of_smooth hν (R.stageMap b j))
  have he' : e.hom ≫ pullback.snd ν (R.stageMap b j) ≫ (R.tower Y).p j =
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ≫ (R.tower Y).p j := by rw [← Category.assoc, he]
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_iso e, he']
  congr 1
  have h1 : e.hom ≫ pullback.fst ν (R.stageMap b j) ≫ ν = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ≫ R.stageMap b j := by
    rw [pullback.condition, ← Category.assoc, he]
  have h2 : e.hom ≫ pullback.fst ν (R.stageMap b j) ≫ ν ≫ (R.tower W).p j =
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ≫ (R.tower Y).p j ≫ b.morphism := by
    rw [← hsq.w]
    simpa only [Category.assoc] using h1 =≫ (R.tower W).p j
  have : Smooth (pullback.fst ν (R.stageMap b j)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback ν (R.stageMap b j)).flip ‹_›
  have : Smooth (e.hom ≫ pullback.fst ν (R.stageMap b j)) := inferInstance
  have hJ : (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j n)).comap (e.hom ≫ pullback.fst ν (R.stageMap b j)) =
      _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ⁻¹' (R.tower Y).B j n) := by
    rw [_root_.Desingularization.FunctorialResolution.SmoothPullback.comap_reducedIdeal_of_smooth (e.hom ≫ pullback.fst ν (R.stageMap b j)), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R b j).2.2.2.2 n]
    congr 1
    ext x
    simp only [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, h1, Scheme.Hom.comp_apply]
  simp only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
    ← Scheme.IdealSheafData.comap_comp, Category.assoc]
  rw [h2, hJ]

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_pushed_divisor_ideals : _root_.Desingularization.FunctorialResolution.GoodSetups.PushedDivisorIdealsExist.{u} := by
  intro k _ _ p _ _ s j R W hW hdom 𝔞 hnorm hnd hcan r cidx
  obtain ⟨N, ν, hfin, hnorN, hU, hNBl⟩ := hnorm
  have hν : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization ν := ⟨hfin, hnorN, hU⟩
  have := W.variety.lft
  have := W.variety.qc
  have := W.variety.reduced
  have : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R W j
  have hpc : ∀ D : Fin r, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞)
        (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j (cidx D))) d).comap (ν ≫ (R.tower W).p j) =
      ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j)) ^ d *
        _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j (cidx D)) := fun D =>
    _root_.Desingularization.FunctorialResolution.BlowupIdealPullback.exists_pullback_eq_pow_mul W.variety.X N (ν ≫ (R.tower W).p j) _ _ hnd (fun x _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stalk_isDomain_isIntegrallyClosed W x) hNBl
  choose d₀ hd₀ using hpc
  let 𝔡 : ℕ → Fin r → Ideal Γ(W.variety.X, ⊤) := fun d D => Scheme.IdealSheafData.equivOfIsAffine
    (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞)
      (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j (cidx D))) d)
  have e𝔡 : ∀ d D, Scheme.IdealSheafData.ofIdealTop (𝔡 d D) =
      _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞)
        (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j (cidx D))) d := fun d D =>
    Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply _
  refine ⟨Finset.univ.sup d₀, fun d hd => ⟨𝔡 d, ⟨N, ν, hfin, hnorN, hU, hNBl, fun D => ?_⟩, fun D => ?_⟩⟩
  · rw [e𝔡]
    exact hd₀ D d (le_trans (Finset.le_sup (Finset.mem_univ D)) hd)
  · intro Y hY b₁ b₂
    have key : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, Scheme.IdealSheafData.ofIdealTop ((𝔡 d D).map b.morphism.appTop.hom) =
        _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ≫ (R.tower Y).p j)
          (Scheme.IdealSheafData.ofIdealTop (𝔞.map b.morphism.appTop.hom))
          (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R _root_.Desingularization.FunctorialResolution.normalization_exists Y j ⁻¹' (R.tower Y).B j (cidx D))) d := by
      intro b
      rw [← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop, e𝔡, comap_idealSheaf_of_normalization R b ν hν, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop]
    have h := key b₁
    rw [hcan Y hY b₁ b₂, ← key b₂] at h
    have h' := congrArg (fun I : Y.variety.X.IdealSheafData => I.ideal ⟨⊤, isAffineOpen_top Y.variety.X⟩) h
    simpa only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top] using h'

end

end Desingularization.FunctorialResolution.GoodSetups.PushedIdeals
