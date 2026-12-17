import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.FiniteColumns
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.boundary_components_finite : _root_.Desingularization.FunctorialResolution.GoodSetups.BoundaryComponentsFinite.{u} := by
  intro k _ s j R W
  have hfin : {n | ((R.tower W).B j n).Nonempty}.Finite := ((R.tower_admissible W).choose_spec.2.2 j).2.2.2.2.2.2.2.2.1
  refine ⟨hfin.toFinset.card, (hfin.toFinset.orderEmbOfFin rfl).toEmbedding, fun m hm => ?_⟩
  have hm' : m ∉ hfin.toFinset := by
    intro h
    apply hm
    have := Finset.range_orderEmbOfFin hfin.toFinset rfl
    rw [← Finset.mem_coe, ← this] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hm'
  exact hm'

end

end Desingularization.FunctorialResolution.GoodSetups.FiniteColumns
