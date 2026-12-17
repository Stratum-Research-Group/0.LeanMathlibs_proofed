import Desingularization.FunctorialResolution.FunctorialBlowupTower.SmoothMorphismsAndTowerMaps
import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.FunctorialBlowupTower

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma smooth_map {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i : ℕ) : Smooth (R.map a i) := by
  have := a.smooth
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) (R.map_isPullback_unique a i).1.flip ‹_›

lemma reduced_stage (V : Desingularization.Functorial.Variety k) (i : ℕ) : IsReduced ((R.T V).stage i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.2.1

lemma proper_projection (V : Desingularization.Functorial.Variety k) (i : ℕ) : IsProper ((R.T V).toBase i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.1

lemma locallyOfFiniteType_stage (V : Desingularization.Functorial.Variety k) (i : ℕ) : LocallyOfFiniteType ((R.T V).toBase i ≫ V.structureMap) := by
  have := R.proper_projection V i
  have := V.locally_of_finite_type
  infer_instance

lemma regular_map_iff [PerfectField k] (hRS : Ingredients.RegularIffRegularUnderSmooth.{u}) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (z : (R.T W).stage j) :
    IsRegularLocalRing (((R.T W).stage j).presheaf.stalk z) ↔
      IsRegularLocalRing (((R.T V).stage j).presheaf.stalk (R.map a j z)) := by
  have := R.smooth_map a j
  have := R.reduced_stage W j
  have := R.reduced_stage V j
  have := R.locallyOfFiniteType_stage W j
  have := R.locallyOfFiniteType_stage V j
  refine hRS k ((R.T W).stage j) ((R.T V).stage j) ((R.T W).toBase j ≫ W.structureMap) ((R.T V).toBase j ≫ V.structureMap) (R.map a j) ?_ z
  rw [← Category.assoc, R.map_comp_projection, Category.assoc, a.overK]

lemma singularLocus_eq_preimage [PerfectField k] (hRS : Ingredients.RegularIffRegularUnderSmooth.{u}) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) :
    R.singularImage W = a.f ⁻¹' R.singularImage V := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨R.map a j z, fun h ↦ hz ((R.regular_map_iff hRS a z).mpr h), ?_⟩
    show ((R.T V).toBase j) (R.map a j z) = a.f ((R.T W).toBase j z)
    rw [← Scheme.Hom.comp_apply, R.map_comp_projection, Scheme.Hom.comp_apply]
  · rintro ⟨z, hz, hzy⟩
    have hP := (R.map_isPullback_unique a j).1
    obtain ⟨z₀, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback z y hzy
    refine ⟨hP.isoPullback.inv z₀, ?_, ?_⟩
    · intro hreg
      apply hz
      have := (R.regular_map_iff hRS a (hP.isoPullback.inv z₀)).mp hreg
      rwa [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, h1] at this
    · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, h2]

end Desingularization.FunctorialResolution.FunctorialBlowupTower
