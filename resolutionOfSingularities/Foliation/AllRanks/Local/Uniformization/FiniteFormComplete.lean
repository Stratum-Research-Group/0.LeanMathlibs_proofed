import Foliation.AllRanks.Local.Uniformization.FiniteCover
import Foliation.AllRanks.Local.Uniformization.FreeStronglyGoodSpreading
import Foliation.AllRanks.Local.Uniformization.WeakVGSpreading

universe u

namespace Foliation.AllRanks.Local.Uniformization

theorem ggAtSpreads : GGAtSpreads.{u} := ggAtSpreads_of_regularBoundarySpreads regularBoundarySpreads

theorem localUniformizationUpToKummerCovers_finite : Statement.LocalUniformizationUpToKummerCoversFinite.{u} := localUniformizationUpToKummerCovers_finite_of_weakVGSpreads (weakVGSpreads_of_ggAtSpreads ggAtSpreads)

end Foliation.AllRanks.Local.Uniformization
