import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ReductionModMaximal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
universe u

section
variable {κ : Type u} [Field κ] {σ : Type}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ κ) := NoZeroDivisors.to_isDomain _

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
