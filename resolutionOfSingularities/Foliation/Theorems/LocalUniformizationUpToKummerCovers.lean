import Foliation.AllRanks.Local.Uniformization.EveryValuation
import Foliation.AllRanks.Local.Uniformization.FiniteFormComplete

universe u

namespace Foliation.Theorems

theorem localUniformizationUpToKummerCovers : Statement.LocalUniformizationUpToKummerCovers.{u} := AllRanks.Local.Uniformization.localUniformizationUpToKummerCovers_everyValuation

theorem localUniformizationUpToKummerCoversFinite : Statement.LocalUniformizationUpToKummerCoversFinite.{u} := AllRanks.Local.Uniformization.localUniformizationUpToKummerCovers_finite

end Foliation.Theorems
