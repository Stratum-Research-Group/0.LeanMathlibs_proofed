import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension

open WittVector

theorem wittVectorUnit (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] :
    IsUnitOfIsUnitConstantCoeff p O := by
  intro w hw
  obtain ⟨a, ha⟩ := hw
  rw [constantCoeff_apply] at ha
  exact (mkUnit ha.symm).isUnit

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension
