import Foliation.AllRanks.Local.Slicing.KummerSubfieldReduction
import Foliation.AllRanks.Local.GradedData.KummerRootRenormalisation

universe u

namespace Foliation.AllRanks.Local.Slicing

variable (k : Type u) [Field k] [CharZero k]

theorem existsNormalizedWeakKummerData : ExistsNormalizedWeakKummerData.{u} k := existsNormalizedWeakKummerData_of_abstract k GradedData.kummerRootsRenormalise

end Foliation.AllRanks.Local.Slicing
