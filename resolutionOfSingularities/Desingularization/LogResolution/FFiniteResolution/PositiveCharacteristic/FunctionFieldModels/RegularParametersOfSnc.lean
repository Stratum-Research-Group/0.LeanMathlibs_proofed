import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TwoBlowupsRegularSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.NormalizedBlowupModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TranscendenceDegreeFunctionField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace SimpleNormalCrossingsStalks
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_regularParameters_of_isSimpleNormalCrossingsAt (hSR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.SncIffRegularMonomialBoundary k) {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : FunctionFieldModel S₂ k K) (w : S₂)
    (P : IdealSheaf k K) (hpt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint (M₂.stalkSubalgebra w)) (hs : IsSimpleNormalCrossingsAt P (M₂.stalkSubalgebra w)) (V : S₂.Opens)
    (hV : ∀ (w' : S₂) (_ : w' ⤳ w) (g : K), g ∈ M₂.stalkSubalgebra w → radicalIn (M₂.stalkSubalgebra w) (P (M₂.stalkSubalgebra w)) = radicalIn (M₂.stalkSubalgebra w) {g} →
      (w' ∈ V ↔ IsUnitIn (M₂.stalkSubalgebra w') g)) :
    ∃ (_ : IsRegularLocalRing (S₂.presheaf.stalk w)) (m : ℕ) (z : Fin m → S₂.presheaf.stalk w)
      (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
      ringKrullDim (S₂.presheaf.stalk w) = m ∧
      ∀ (w' : S₂) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (S₂.presheaf.stalkSpecializes h (∏ i ∈ S, z i)) := by
  have := isLocalRing_stalkSubalgebra M₂ w
  obtain ⟨hreg, m, z, s, hspan, hdim, hrad⟩ := (hSR K P (M₂.stalkSubalgebra w) hpt).1 hs
  let e := VarietyCharts.stalkEquiv M₂ w
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h1 : Ideal.map e.symm (Ideal.span (Set.range z)) = Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro w' h
    have hg : VarietyCharts.stalkToField M₂ w (∏ i ∈ s, e.symm (z i)) = ((∏ i ∈ s, z i : M₂.stalkSubalgebra w) : K) := by
      rw [← coe_stalkEquiv, map_prod]
      simp [e]
    rw [isUnit_iff_isUnitIn_stalkToField M₂ w']
    erw [stalkToField_stalkSpecializes M₂ h]
    rw [hg]
    exact hV w' h _ (∏ i ∈ s, z i : M₂.stalkSubalgebra w).2 hrad
end SimpleNormalCrossingsStalks
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
