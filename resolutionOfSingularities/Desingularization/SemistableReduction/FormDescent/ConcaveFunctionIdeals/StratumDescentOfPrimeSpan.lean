import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescentLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealValuativeCriterion
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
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

theorem uniformizerForm_mem_subalgebra (L : FunctionFieldForm g K) (A : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ A :=
  A.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem hasLogCoordinates_of_mem_spec_of_uniformizer_nonunit (h : LevelPropertiesOfDiscrete g) (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (hpt : IsPoint S)
    (C' : LogCoordinates S (L.uniformizerIdeal S)) {η : Subalgebra L.valuation.integer L.FormField} (hηspec : η ∈ spec S) (hηv : L.uniformizerForm ∈ nonunitsIn η) :
    HasLogCoordinates L.uniformizerIdeal η := by
  have hB := h.specLocalization_properties L.toDiscreteSubfieldOver
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  have hGen : IsGeneratedOn A₀ L.uniformizerIdeal {L.uniformizerForm} :=
    ⟨Set.singleton_subset_iff.2 (uniformizerForm_mem_subalgebra L A₀), fun _ _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ :=
    ValuedFieldAxioms.logChartNearGoodPoint L.valuation (h.valuedFieldFoundations L.toDiscreteSubfieldOver) (h.inf L.toDiscreteSubfieldOver) L.FormField L.uniformizerIdeal A₀ S hA₀ hRA₀
      ⟨{L.uniformizerForm}, Set.finite_singleton _, hGen⟩ C'
  have hA := hB.away_chart hA₀ hsA hsU.2.1
  have hRA : S ∈ spec (away A₀ s) := by
    rw [hA.2]
    exact ⟨hRA₀, hsU⟩
  obtain ⟨C'', -⟩ := h.logChartGoodAtVerticalPoints L.toDiscreteSubfieldOver L.FormField L.uniformizerIdeal _ _ _ _ C'.e C'.monoid C'.y C'.W a₀ hLC η
    (hB.trans hRA hηspec) ⟨L.subfieldUniformizer, fun h0 => L.ne (congrArg Subtype.val h0), L.lt, hηv⟩
  exact ⟨C''⟩

theorem stratumDescends_of_isPrime_of_nonUnitMonomialMemSpan (hLv : LevelDescentHypotheses.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (h : LevelPropertiesOfDiscrete g) (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hF : IsFunctionField g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hGL : HasLogCoordOfLevel L R)
    (hpt : IsPoint (L.restrictSubalgebra R)) (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) : StratumDescends L R := by
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨C', -⟩ := hCD p kk g K L R hF hV hP C he hy hW ht
  have hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨_, C.maxl.symm⟩
  exact stratumDescends_of_hasLogCoordinates hLv L hV hP hLevelStratumIdealIsPrime hOM hI (hasLogCoordinates_of_mem_spec_of_uniformizer_nonunit h L _ hpt C' (units_stratum_restrictSubalgebra L R hLevelStratumIdealIsPrime).1
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.coe_mem_nonunitsIn_localizationAt hLevelStratumIdealIsPrime (uniformizerForm_mem_levelStratumIdeal L hV)))

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
