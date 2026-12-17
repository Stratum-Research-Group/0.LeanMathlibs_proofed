import Desingularization.Ultralimits.CoeffVanishingIdeal
import Desingularization.LogResolution.UniformizationStates.PolynomialActions

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusRootComponent

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n m' : ℕ}
  (T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E)

noncomputable def jacobianFirstBlock (t : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i l => coeff (Finsupp.single (Sum.inl l) 1) (T (t i))

end

end Desingularization.LogResolution.FiberSystems.FrobeniusRootComponent
