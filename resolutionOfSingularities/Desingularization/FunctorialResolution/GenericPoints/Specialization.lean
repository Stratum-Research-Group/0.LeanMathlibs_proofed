import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.GenericPoints

section

variable {X : Type*} [TopologicalSpace X]

lemma exists_generic_point_specializes [QuasiSober X] (z : X) : ∃ g : X, g ⤳ z ∧ closure {g} ∈ irreducibleComponents X := by
  obtain ⟨Z, hZ, hzZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z} isIrreducible_singleton
  obtain ⟨g, hg⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  refine ⟨g, ?_, ?_⟩
  · rw [specializes_iff_mem_closure, hg.def]
    exact hzZ rfl
  · rw [hg.def]
    exact hZ

lemma eq_of_specializes_generic [T0Space X] {g h : X} (hg : closure {g} ∈ irreducibleComponents X) (hh : h ⤳ g) : h = g := by
  have hsub : closure {g} ⊆ closure {h} :=
    closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hh)) isClosed_closure
  have hle : closure {h} ⊆ closure {g} := hg.2 isIrreducible_singleton.closure hsub
  have hgh : g ⤳ h := specializes_iff_mem_closure.mpr (hle (subset_closure rfl))
  exact (hh.antisymm hgh).eq

lemma closure_mem_irreducibleComponents_of_minimal [QuasiSober X] [T0Space X] {y : X} (hy : ∀ h : X, h ⤳ y → h = y) :
    closure {y} ∈ irreducibleComponents X := by
  obtain ⟨Z, hZ, hyZ⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (closure {y}) isIrreducible_singleton.closure
  obtain ⟨g, hg⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  have hgy : g ⤳ y := by
    rw [specializes_iff_mem_closure, hg.def]
    exact hyZ (subset_closure rfl)
  have hgeq : g = y := hy g hgy
  rw [← hgeq, hg.def]
  exact hZ

lemma generic_mem_of_dense_open [NoetherianSpace X] {y : X} (hy : closure {y} ∈ irreducibleComponents X) {D : Set X}
    (hD : IsOpen D) (hd : Dense D) : y ∈ D := by
  obtain ⟨o, ho, hne, hoZ⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hy
  have hgen : IsGenericPoint y (closure {y}) := isGenericPoint_closure
  rw [hgen.mem_open_set_iff hD]
  obtain ⟨x, hxo, hxD⟩ := hd.inter_open_nonempty o ho hne
  exact ⟨x, hoZ hxo, hxD⟩

end

open Desingularization.FunctorialResolution Desingularization.Functorial

theorem towerLocalization_noetherian_reduced : Ingredients.TowerLocalizationNoetherianReduced.{u} := by
  intro k _ j R W w
  have := SmoothBaseChangeOfTower.variety_noetherian W
  have := SmoothBaseChangeOfTower.tower_proper R W
  have := SmoothBaseChangeOfTower.tower_reduced R W
  let f := (R.T W).toBase j
  let g := W.scheme.fromSpecStalk w
  change IsNoetherian (pullback f g) ∧ IsReduced (pullback f g)
  refine ⟨?_, ?_⟩
  · have : IsLocallyNoetherian (pullback f g) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
    have : CompactSpace ↥(pullback f g : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f g)
    exact AlgebraicGeometry.IsNoetherian.mk
  · have : ∀ x : ↥(pullback f g : Scheme.{u}), _root_.IsReduced ((pullback f g).presheaf.stalk x) := by
      intro x
      have := RegularityAlongSmooth.isIso_stalkMap_of_flat_preimmersion (pullback.fst f g) x
      exact isReduced_of_injective (inv ((pullback.fst f g).stalkMap x)).hom
        ((ConcreteCategory.bijective_of_isIso (inv ((pullback.fst f g).stalkMap x))).1)
    exact isReduced_of_isReduced_stalk _

end Desingularization.FunctorialResolution.GenericPoints
