import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartGeneration
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

section
variable {K' : Type u} [Field K']

def laurentMonomial {l : ℕ} (v : Fin l → K') (d : Fin l → ℤ) : K' := ∏ j, v j ^ d j
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
