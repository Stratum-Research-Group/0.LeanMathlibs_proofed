import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealCoherenceOnStrata
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidOfLogChart
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumValuation
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceRadicalPrime
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceIdealPrimality
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.LocalToricity
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelPoints
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.QuotientPowUniformizer
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HasFormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StratumDescentCoherence
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StratumDescentOfLevels

namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u

theorem modelIdealCoherent_of_spread_of_directed (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hSP : FormModelVerticalPointsBijective.{u}) (hLv : LevelDescentHypotheses.{u}) (hDir : FieldFormsDirected.{u}) (hL0 : HasFormMonotone.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g) : CoherenceCriterionOverAllGrounds.{u} :=
  modelIdealCoherent_of_stratumDescent hSp hSP (coordinateDescent_of_splitting hLv.split hLv.ld) (formOfExtendedSubmoduleEq_of_integersSplit hLv.split hLv.ld) hL
    (fun kk _ _ _ g _ L => locallyToric_discreteSubfield_of_faceRadicalPrime (hL kk g) L
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.faceRadicalPrime_of_polytopeMonoidFinitelyGenerated L.valuation (LogChartAxioms.specLocalizationProperties L.valuation ((hL kk g).openE L) ((hL kk g).inf L))
        (LogChartAxioms.logChartNearGoodPoint L.valuation ((hL kk g).openE L) ((hL kk g).inf L)) ((hL kk g).openE L).m1))
    (stratumDescent_exists_of_levels hLv hDir hL0 hL)

theorem modelIdealCoherent_of_forall_levelStructure
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g) : CoherenceCriterionOverAllGrounds.{u} :=
  modelIdealCoherent_of_spread_of_directed existsModelOfCoveredByFormCharts formModelPoints
    ⟨quotientPowUniformizerEqForm, integersSplitOverLevelIntegers, linearIndepOverFieldFormOfLevelField, isMaximalIdealOfLocalForm⟩ fieldFormsDirected hasFormMonotone hL

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
