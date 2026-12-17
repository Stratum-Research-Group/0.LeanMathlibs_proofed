import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeparableFiberModel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PurelyInseparableFibrationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PthRootFibrationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeparableIntermediateField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Thickening
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem isClosed_allRoots (hVol : fiberVolume k p) (hFH : fiberHom k) : ExistsFibrationExtensionPurelyInseparable k p :=
  existsFibrationExtensionPurelyInseparable_of_adjoin (existsFibrationExtensionAdjoinPthRoot_of_rootChart exists_rootChart hFH) hVol

theorem isClosed_polynomialRoots (hVC : valuationCompatibleFiber k p) (hVol : fiberVolume k p) (hFH : fiberHom k) : AffineSemistableModels.chartPolynomial k p :=
  exists_pthRoot_polynomial intermediateField_isSeparable hVC (isClosed_allRoots hVol hFH) fiberConnectedComponents_of_charP hFH

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
