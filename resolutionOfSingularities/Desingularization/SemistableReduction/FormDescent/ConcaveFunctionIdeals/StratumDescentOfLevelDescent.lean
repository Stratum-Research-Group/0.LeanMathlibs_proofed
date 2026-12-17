import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescentLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChart
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdealPrime
import Desingularization.SemistableReduction.LevelModels.RationalCones.EtaleReduced
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceRadicalPrime
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceIdealPrimality
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.NonunitMonomialSpan
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.NonunitMonomialIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescentOfSplitting
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescentOfPrimeSpan
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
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
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

theorem stratumDescendsOfVertical_of_levelDescent (hLv : LevelDescentHypotheses.{u}) (hDir : FieldFormsDirected.{u}) (hL0 : HasFormMonotone.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g) :
    StratumDescendsOfVertical.{u} := by
  intro p _ kk _ _ _ g K _ _ L R hF hV hP hGL hpt
  have h := hL p kk g
  have hCD := logCoordDescends_of_split hLv.split hLv.ld
  have hO := h.valuedFieldFoundations L.toDiscreteSubfieldOver
  have hΛ := h.inf L.toDiscreteSubfieldOver
  have hFP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime L.valuation :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.faceRadicalPrime_of_polytopeMonoidFinitelyGenerated L.valuation (ValuedFieldAxioms.specLocalization_properties L.valuation hO hΛ)
      (ValuedFieldAxioms.logChartNearGoodPoint L.valuation hO hΛ) hO.m1
  have hpt0 := hpt L le_rfl
  exact stratumDescends_of_isPrime_of_nonUnitMonomialMemSpan hLv hCD p h L R hF hV hP hGL hpt0
    (levelStratumIdealIsPrime_of_faceRadicalPrime hCD p h L hFP (faceIdealPrime_of_discretelyValuedBaseSubfield L.valuation) R hF hV hP hGL hpt0)
    (nonUnitMonomialMemSpan_of_isPoint hDir hL0 hCD p h L R hF hV hP hGL hpt)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
