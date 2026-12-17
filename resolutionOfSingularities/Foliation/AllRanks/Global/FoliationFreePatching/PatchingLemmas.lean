import Foliation.AllRanks.Global.FoliationFreePatching.SeparatingFunctionsAndCutValues
import Foliation.AllRanks.Global.FoliationFreePatching.NormalizedBlowupOpens
import Foliation.AllRanks.Global.FoliationFreePatching.StrongSeeingRefinement
import Foliation.AllRanks.Global.FoliationFreePatching.CutOffIdeals

namespace Foliation.AllRanks.Global.FoliationFreePatching

universe u

theorem existsStructureStronglySeeing : ExistsStructureStronglySeeing.{u} := existsStructureStronglySeeing'
theorem cutOffIdealsExist : CutOffIdealsExist.{u} := cutOffIdealsExist'
theorem normalizedBlowupStaysOpenInModel : NormalizedBlowupStaysOpenInModel.{u} := normalizedBlowupStaysOpenInModel'

end Foliation.AllRanks.Global.FoliationFreePatching
