import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ComponentLogResolutionDefs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem localLogResolutionWithDivisorsOfCompletePosResidueChar_of_componentLogResolution (hC : LocalLogResolutionOfComponentLogResolution.{u}) (hP : ComponentLogResolutionCompleteLocal.{u}) : LocalLogResolutionWithDivisorsOfCompletePosResidueChar.{u} := by
  intro p _ A _ _ _ hc _ hf
  exact hC p A hc hf (hP p A hc hf)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
