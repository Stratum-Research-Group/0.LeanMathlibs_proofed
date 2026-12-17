import Foliation.AllRanks.Local.LieAlgebroid.ConnectionsAndSymmetries
import Foliation.AllRanks.Local.LieAlgebroid.IsotropyActsWithoutNilpotents

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

theorem noNilpotents_on_secondNormal : IsotropyActsWithoutNilpotents.{u} := isotropy_acts_without_nilpotents

theorem residueAlgebroidExists : ExistsMatrixModelOfResidueAlgebroid.{u} := residueAlgebroidExists_of_noNilpotents noNilpotents_on_secondNormal

end Foliation.AllRanks.Local.LieAlgebroid
