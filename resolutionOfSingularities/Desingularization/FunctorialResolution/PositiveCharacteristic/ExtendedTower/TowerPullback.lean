import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.CentersAndColorPreimages
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.AppendTower
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.TowerPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower_isTowerPullback (hOK : J.IsAdmissible) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j))
    (hN : ∀ m, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) m = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.exceptionalColor R J W (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W) m)
    (hclV : IsClosed (R.unresolvedLocus V)) (hscV : R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V) (hclW : IsClosed (R.unresolvedLocus W))
    (hscW : R.unresolvedLocus W ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport W) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J W) a.morphism := by
  let G' := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap (T := R.tower V) (T' := R.tower W) (j := j) (R.stageMap a) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3)
  have ng_le : ∀ {i} (h : i ≤ j), G' i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ R.stageMap a i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).inv := fun h => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap_of_le _ _ h
  have ng_gt : ∀ {i} (h : ¬ i ≤ j), G' i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3 ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).inv := fun h => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap_of_not_le _ _ h
  have sqB := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap_isPullback R J a h3
  refine ⟨G', fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · by_cases h : i ≤ j
    · rw [ng_le h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V h]
      exact _root_.Desingularization.FunctorialResolution.TowerAppend.isPullback_conj_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a i) _ _
    · rw [ng_gt h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le V h]
      exact _root_.Desingularization.FunctorialResolution.TowerAppend.isPullback_conj_iso (sqB.paste_vert (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j)) _ _
  · intro h' hh'
    by_cases h : i ≤ j
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V h] at hh'
      have hu := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a i).2.1 ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).inv ≫ h' ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom) (by
        simp only [Category.assoc] at hh' ⊢
        rw [hh', Iso.inv_hom_id_assoc])
      rw [ng_le h, ← hu]
      simp
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le V h] at hh'
      obtain ⟨GV, hGV, -, -⟩ := R.tower_admissible V
      obtain ⟨GW, hGW, -, -⟩ := R.tower_admissible W
      obtain ⟨-, -, -, qv4⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowup_properties R J hOK V hclV hscV GV hGV
      obtain ⟨-, qw2, qw3, -⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowup_properties R J hOK W hclW hscW GW hGW
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R V j
      have : IsProper (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) := by
        have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage R V j
        exact _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V)
      have hUR : ∀ y ∈ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W ≫ (R.tower W).p j) ⁻¹ᵁ GW), a.morphism ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W ≫ (R.tower W).p j) y) ∈ GV := by
        intro y hy
        have h1 : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W ≫ (R.tower W).p j) y ∈ (GW : Set W.variety.X) := hy
        show _ ∈ (GV : Set V.variety.X)
        rw [hGW] at h1
        rw [hGV]
        intro hc
        apply h1
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hc
        exact Set.mem_iUnion.mpr ⟨n, by rw [a.boundary_eq_preimage n]; exact hn⟩
      have hq := _root_.Desingularization.FunctorialResolution.TowerAppend.hom_ext_of_dense (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j) GV (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J W ≫ (R.tower W).p j) a.morphism
        _ qw3 hUR (h1 := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).inv ≫ h' ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom) (h2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap R J a h3)
        (by simp only [Category.assoc] at hh' ⊢; rw [hh', Iso.inv_hom_id_assoc])
        (by rw [← Category.assoc, sqB.w, Category.assoc, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_isPullback R a j).w, Category.assoc])
      rw [ng_gt h, ← hq]
      simp
  · rcases lt_trichotomy i j with h | h | h
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_lt W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_lt V h, ng_le h.le, ng_le h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a i).2.2.1]
    · subst h
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_self W, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_self V, ng_le le_rfl, ng_gt (by omega)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% sqB.w]
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_gt W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_gt V h, ng_gt (by omega), ng_gt (by omega)]
      simp
  · rcases lt_trichotomy i j with h | h | h
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_lt W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_lt V h, ng_le h.le, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a i).2.2.2.1, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp]
      congr 1
      simp
    · subst h
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_self W, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_self V, ng_le le_rfl, h3, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp]
      congr 1
      simp
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_gt W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_gt V h, Scheme.IdealSheafData.comap_top]
  · intro n
    by_cases h : i ≤ j
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V h, ng_le h, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageMap_spec R a i).2.2.2.2 n]
      ext x
      simp only [Set.mem_preimage, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le W h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V h, ng_gt h, ← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_preimage a h3 hN n]
      ext x
      simp only [Set.mem_preimage, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply]

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.TowerPullback
