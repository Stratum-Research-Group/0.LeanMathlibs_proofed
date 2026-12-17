import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidOfLogChart
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumValuation
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceRadicalPrime
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceIdealPrimality
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CoordinateDescent
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.UniformizerPrime
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.MonomialSplit

namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u

theorem stratumDescent_exists_of_levels (hLv : LevelDescentHypotheses.{u}) (hDir : FieldFormsDirected.{u}) (hL0 : HasFormMonotone.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g) :
    StratumDescendsOfGoodLevel.{u} := by
  intro kk _ _ _ g _ K _ _ L R hF hV hP hGL hpt
  have h := hL kk g
  have hCD := coordinateDescent_of_splitting hLv.split hLv.ld
  have hO := h.openE L.toDiscreteSubfieldOver
  have hΛ := h.inf L.toDiscreteSubfieldOver
  have hFP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime L.valuation :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.faceRadicalPrime_of_polytopeMonoidFinitelyGenerated L.valuation (LogChartAxioms.specLocalizationProperties L.valuation hO hΛ)
      (LogChartAxioms.logChartNearGoodPoint L.valuation hO hΛ) hO.m1
  have hpP := uniformizerPrime_of_isPoint hCD h L hFP (faceIdealPrime_of_discretelyValuedBaseSubfield L.valuation) R hF hV hP hGL (hpt L le_rfl)
  have hOS := monomialSplit_of_forall_isPoint hDir hL0 hCD h L R hF hV hP hGL hpt
  exact stratumDescent_of_uniformizerPrime_of_monomialSplit hLv hCD h L R hF hV hP hGL (hpt L le_rfl) hpP hOS

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
