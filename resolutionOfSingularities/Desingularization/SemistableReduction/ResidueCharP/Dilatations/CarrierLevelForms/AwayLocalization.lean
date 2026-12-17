import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueMonoidTermAlgebra
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.IntegrallyClosedPolynomialRings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogCoordinateIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints

theorem isAlgebraic_of_formallyUnramified (P K : Type*) [CommRing P] [IsDomain P] [Field K] [Algebra P K] [FaithfulSMul P K]
    [Algebra.FormallyUnramified P K] [Algebra.EssFiniteType P K] : Algebra.IsAlgebraic P K := by
  let _ := FractionRing.liftAlgebra P K
  have := FractionRing.isScalarTower_liftAlgebra P K
  have : Algebra.FormallyUnramified (FractionRing P) K :=
    Algebra.FormallyUnramified.of_restrictScalars P (FractionRing P) K
  have : Algebra.EssFiniteType (FractionRing P) K := Algebra.EssFiniteType.of_comp P (FractionRing P) K
  have : Algebra.IsSeparable (FractionRing P) K :=
    (Algebra.FormallyUnramified.iff_isSeparable (FractionRing P) K).1 inferInstance
  have : Algebra.IsAlgebraic (FractionRing P) K := inferInstance
  exact (IsFractionRing.comap_isAlgebraic_iff (A := P) (K := FractionRing P) (C := K)).2 this

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
