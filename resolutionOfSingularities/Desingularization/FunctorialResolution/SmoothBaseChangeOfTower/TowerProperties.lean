import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.FunctorialResolution.GenericPointsFlat
import Desingularization.FunctorialResolution.RegularLocus
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial Topology

universe u

namespace Desingularization.FunctorialResolution.SmoothBaseChangeOfTower

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma map_isPullback {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) :
    IsPullback (R.map a j) ((R.T W).toBase j) ((R.T V).toBase j) a.f := by
  exact (Classical.choose_spec (R.func V W a) j).1

lemma map_smooth {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) : Smooth (R.map a j) := by
  have h : Smooth a.f := a.smooth
  exact MorphismProperty.of_isPullback (P := @Smooth) (map_isPullback R a).flip h

lemma tower_reduced (V : Desingularization.Functorial.Variety k) : IsReduced ((R.T V).stage j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.2.1

lemma tower_proper (V : Desingularization.Functorial.Variety k) : IsProper ((R.T V).toBase j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.1

lemma tower_locallyOfFiniteType (V : Desingularization.Functorial.Variety k) : LocallyOfFiniteType ((R.T V).toBase j ≫ V.structureMap) := by
  haveI := tower_proper R V
  haveI := V.locally_of_finite_type
  infer_instance

lemma variety_noetherian (V : Desingularization.Functorial.Variety k) : IsNoetherian V.scheme := by
  haveI := V.locally_of_finite_type
  haveI := V.quasi_compact
  haveI : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian V.structureMap
  haveI : CompactSpace V.scheme := QuasiCompact.compactSpace_of_compactSpace V.structureMap
  exact {}

lemma nonRegularLocus_eq_preimage [PerfectField k] {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) :
    Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus ((R.T W).stage j) = R.map a j ⁻¹' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus ((R.T V).stage j) := by
  haveI := tower_reduced R V
  haveI := tower_reduced R W
  haveI := tower_locallyOfFiniteType R V
  haveI := tower_locallyOfFiniteType R W
  haveI := map_smooth R a
  have hcomm : R.map a j ≫ ((R.T V).toBase j ≫ V.structureMap) =
      (R.T W).toBase j ≫ W.structureMap := by
    rw [← Category.assoc, (map_isPullback R a).w, Category.assoc, a.overK]
  ext x
  exact not_congr (regular_iff_regular_under_smooth k _ _ _ _ (R.map a j) hcomm x)

lemma singularLocus_eq_preimage [PerfectField k] {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) : R.singularImage W = a.f ⁻¹' R.singularImage V := by
  unfold FunctorialBlowupTower.singularImage
  rw [nonRegularLocus_eq_preimage R a]
  exact Scheme.image_preimage_eq_of_isPullback (map_isPullback R a) _

lemma isGenericSingular_iff [PerfectField k] {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) :
    R.IsGenericSingularPoint W w ↔ R.IsGenericSingularPoint V (a.f w) ∧ ∀ y : W.scheme, a.f y = a.f w → y ⤳ w → y = w := by
  haveI : Smooth a.f := a.smooth
  unfold FunctorialBlowupTower.IsGenericSingularPoint
  rw [singularLocus_eq_preimage R a]
  exact generic_points_preimage_iff_of_flat V.scheme W.scheme a.f (R.singularImage V) w

lemma singularLocus_closed [PerfectField k] (V : Desingularization.Functorial.Variety k) : IsClosed (R.singularImage V) := by
  haveI := tower_proper R V
  haveI := tower_reduced R V
  haveI := tower_locallyOfFiniteType R V
  have hopen := regularLocus_isOpen k ((R.T V).stage j) ((R.T V).toBase j ≫ V.structureMap)
  exact ((R.T V).toBase j).isClosedMap _ hopen.isClosed_compl

lemma finite_genericSingular [PerfectField k] (V : Desingularization.Functorial.Variety k) : Set.Finite {ξ : V.scheme | R.IsGenericSingularPoint V ξ} := by
  haveI := variety_noetherian V
  obtain ⟨T, hTf, hTc, hTi, hST⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (singularLocus_closed R V)
  have key : ∀ t (ht : t ∈ T), {ξ | ξ ∈ t ∧ R.IsGenericSingularPoint V ξ} ⊆
      {(hTi t ht).genericPoint} := by
    intro t ht ξ hξ
    obtain ⟨hξt, -, hmax⟩ := hξ
    have hg := (hTi t ht).isGenericPoint_genericPoint (hTc t ht)
    have hmem : (hTi t ht).genericPoint ∈ R.singularImage V := by
      rw [hST]; exact Set.mem_sUnion_of_mem hg.mem ht
    exact (hmax _ hmem (hg.specializes hξt)).symm
  refine (hTf.biUnion fun t ht => (Set.finite_singleton _).subset (key t ht)).subset ?_
  intro ξ hξ
  have hξS : ξ ∈ ⋃₀ T := hST ▸ hξ.1
  obtain ⟨t, ht, hξt⟩ := hξS
  exact Set.mem_biUnion ht ⟨hξt, hξ⟩

end Desingularization.FunctorialResolution.SmoothBaseChangeOfTower
