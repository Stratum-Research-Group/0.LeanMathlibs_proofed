import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerForm
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem not_isUnitIn_uniformizerForm (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hRv : IsVertical g R) : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) :=
  mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem L R (by rw [inclusion_uniformizerForm_eq_algebraMap]; exact algebraMap_mem_nonunitsIn_of_isVertical_of_valuation_lt_one R hRv L.lt)

theorem numVertices_pos (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hRv : IsVertical g R) {πR : Set L.FormField} (C : LogCoordinates (L.restrictSubalgebra R) πR) : 0 < C.m := by
  rcases Nat.eq_zero_or_pos C.m with h0 | h0
  · exfalso
    have h1 := (C.hor h0).2
    have hp := not_isUnitIn_uniformizerForm L R hRv
    have hne : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
    refine hp.2 ⟨hp.1, ?_, ?_⟩
    · exact (map_ne_zero (algebraMap L.E L.FormField)).2 hne
    · have := h1 (L.subfieldUniformizer)⁻¹
      rwa [map_inv₀] at this
  · exact h0

theorem good_discreteSubfield_of_subfield_eq (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (C : LogCoordinates R (groundConstantIdealOnBase g K R)) (C' : LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)))
    (h : SameLogCoord L C C') : HasLogCoordOfLevel L R := by
  obtain ⟨hr, hm, hc, hd, he, ht, hy, hW⟩ := h
  refine ⟨C, fun a => ⟨C'.e (Fin.cast hr.symm a), ?_⟩, fun a => ⟨C'.y (Fin.cast hc.symm a), ?_⟩, fun a => ⟨C'.W (Fin.cast hd.symm a), ?_⟩, fun s a => ?_⟩
  · rw [he]; simp
  · rw [hy]; simp
  · rw [hW]; simp
  · have := ht (Fin.cast hm.symm s) (Fin.cast hr.symm a)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [← this]; exact SetLike.coe_mem _

end

end Desingularization.SemistableReduction.LevelIdeals
