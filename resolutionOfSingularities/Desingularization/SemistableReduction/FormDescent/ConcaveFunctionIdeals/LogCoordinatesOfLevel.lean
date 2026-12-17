import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerForm
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateAscent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizerForm_mem_nonunitsIn_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hRv : IsVertical g R) : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) :=
  mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem L R (by rw [inclusion_uniformizerForm_eq_algebraMap]; exact algebraMap_mem_nonunitsIn_of_isVertical_of_valuation_lt_one R hRv L.lt)

theorem numVertices_pos_of_isVertical (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hRv : IsVertical g R) {πR : Set L.FormField} (C : LogCoordinates (L.restrictSubalgebra R) πR) : 0 < C.m := by
  rcases Nat.eq_zero_or_pos C.m with h0 | h0
  · exfalso
    have h1 := (C.hor h0).2
    have hp := uniformizerForm_mem_nonunitsIn_restrictSubalgebra L R hRv
    have hne : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
    refine hp.2 ⟨hp.1, ?_, ?_⟩
    · exact (map_ne_zero (algebraMap L.E L.FormField)).2 hne
    · have := h1 (L.subfieldUniformizer)⁻¹
      rwa [map_inv₀] at this
  · exact h0

theorem hasLogCoordOfLevel_of_sameLogCoord (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (C : LogCoordinates R (groundConstantIdealOnBase g K R)) (C' : LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)))
    (h : SameLogCoord L C C') : HasLogCoordOfLevel L R := by
  obtain ⟨hr, hm, hc, hd, he, ht, hy, hW⟩ := h
  refine ⟨C, fun a => ⟨C'.e (Fin.cast hr.symm a), ?_⟩, fun a => ⟨C'.y (Fin.cast hc.symm a), ?_⟩, fun a => ⟨C'.W (Fin.cast hd.symm a), ?_⟩, fun s a => ?_⟩
  · rw [he]; simp
  · rw [hy]; simp
  · rw [hW]; simp
  · have := ht (Fin.cast hm.symm s) (Fin.cast hr.symm a)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [← this]; exact SetLike.coe_mem _

theorem hasLogCoordOfLevel_of_isLogChart (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (L : FunctionFieldForm g K) (hF : IsFunctionField g K)
    {r c d : ℕ} (A : Subalgebra L.valuation.integer L.FormField) (e : Fin r → L.FormFieldˣ) (Q : Set (L.E × (Fin r → ℤ))) (y : Fin c → L.FormField) (W : Fin d → L.FormField)
    (a₀ : L.E × (Fin r → ℤ)) (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal A e Q y W a₀)
    (R' : Subalgebra g.vE.integer K) (hV : IsVertical g R') (hP : IsPointDefinedOverForm L R')
    (hI : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R') (hS : L.restrictSubalgebra R' ∈ spec A) : HasLogCoordOfLevel L R' := by
  obtain ⟨C', -⟩ := hLevelPropertiesOfDiscrete.logChartGoodAtVerticalPoints L.toDiscreteSubfieldOver L.FormField L.uniformizerIdeal A _ _ _ e Q y W a₀ hLC _ hS
    ⟨L.subfieldUniformizer, fun h => L.ne (congrArg Subtype.val h), L.lt, uniformizerForm_mem_nonunitsIn_restrictSubalgebra L R' hV⟩
  obtain ⟨C, hC⟩ := logCoordAscends p kk g K L R' hF hV hP hI C' (numVertices_pos_of_isVertical L R' hV C')
  exact hasLogCoordOfLevel_of_sameLogCoord L C C' hC
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
