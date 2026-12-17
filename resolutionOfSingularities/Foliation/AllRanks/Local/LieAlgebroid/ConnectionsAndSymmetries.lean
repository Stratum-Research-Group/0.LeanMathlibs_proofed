import Foliation.AllRanks.Local.LieAlgebroid.GradingOfResidueData
import Foliation.AllRanks.Local.LieAlgebroid.LieAlgebroidFrame
import Foliation.AllRanks.Local.LieAlgebroid.DerivationOrder
import Foliation.AllRanks.Local.LieAlgebroid.GeometricToMatrixBridge

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

theorem normalConnections_exist_flat : ResidueConnectionsFlat.{u} := normalConnections_of_grading lieAlgebroidFrameDecomposition connectionResidueMatricesGraded

theorem symmetries_exist : ResidueDataSymmetries.{u} := symmetries_of_gradings lieAlgebroidFrameDecomposition residueStructureConstantsGraded connectionResidueMatricesGraded

theorem residueAlgebroidExists_of_noNilpotents (h11 : IsotropyActsWithoutNilpotents.{u}) : ExistsMatrixModelOfResidueAlgebroid.{u} :=
  residueAlgebroidExists_of_lemmas lieAlgebroidFrameDecomposition derivationOrder_and_boundaryBracket normalConnections_exist_flat symmetries_exist h11

end Foliation.AllRanks.Local.LieAlgebroid
