import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SingularImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smooth_tower_map {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) : Smooth (R.map a i) := by
  have := a.smooth
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a i).1.flip ‹_›

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isReduced_tower_stage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ) : IsReduced ((R.T V).Y i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isProper_tower_projection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ) : IsProper ((R.T V).p i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerStageVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := (R.T V).Y i
  s := (R.T V).p i ≫ V.s
  reduced := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isReduced_tower_stage R V i
  separated := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isProper_tower_projection R V i
    have := V.separated
    infer_instance
  lft := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isProper_tower_projection R V i
    have := V.lft
    infer_instance
  qc := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isProper_tower_projection R V i
    have := V.qc
    infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_stalk_map_iff (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (z : (R.T W).Y j) :
    IsRegularLocalRing (((R.T W).Y j).presheaf.stalk z) ↔
      IsRegularLocalRing (((R.T V).Y j).presheaf.stalk (R.map a j z)) :=
  hRS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerStageVariety R V j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerStageVariety R W j) ⟨R.map a j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smooth_tower_map R a j⟩ z

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.singularImage_eq_preimage (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    R.singularImage W = a.f ⁻¹' R.singularImage V := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨R.map a j z, fun h ↦ hz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_stalk_map_iff R hRS a z).mpr h), ?_⟩
    show ((R.T V).p j) (R.map a j z) = a.f ((R.T W).p j z)
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_condition, Scheme.Hom.comp_apply]
  · rintro ⟨z, hz, hzy⟩
    have hP := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a j).1
    obtain ⟨z₀, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback z y hzy
    refine ⟨hP.isoPullback.inv z₀, ?_, ?_⟩
    · intro hreg
      apply hz
      have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_stalk_map_iff R hRS a (hP.isoPullback.inv z₀)).mp hreg
      rwa [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, h1] at this
    · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, h2]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SingularImage
