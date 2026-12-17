import Foliation.AllRanks.Local.Slicing.SecondGradingRelationConditional
import Foliation.AllRanks.Local.GradedData.KummerRootRenormalisation

universe u

namespace Foliation.AllRanks.Local.Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem secondGradingRelation_holds : SecondGradingExists.{u} k Ω := secondGradingRelation_of_weakDataRelation k Ω GradedData.kummerRootsRenormalise

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

variable (k : Type u) [Field k] [CharZero k]

theorem weakDataMonomialRelationFull_holds : WeakDataMonomialRelationFull.{u} k := weakDataMonomialRelationFull_of_renaming k GradedData.kummerRootsRenormalise

end Foliation.AllRanks.Local.Slicing
