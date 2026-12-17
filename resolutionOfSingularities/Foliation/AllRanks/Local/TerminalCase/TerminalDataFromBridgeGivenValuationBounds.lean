import Foliation.AllRanks.Local.TerminalCase.TerminalDataFromBridge
import Foliation.AllRanks.Local.TerminalCase.DerivationFreeDataExistence
import Foliation.AllRanks.Local.TerminalCase.StructureConstantsHomogeneity

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open LieAlgebroid Statement

theorem terminalData_of_bridge (h2 : ResidueLieAlgebroidStructure.{u}) (h3 : PhiUltrametricAndBracketCompatible.{u}) (h4 : ResidueConnectionsFlat.{u}) (h5 : ResidueDataSymmetries.{u})
    (h11 : IsotropyActsWithoutNilpotents.{u}) : GaloisFixedBasisOfBridge.{u} :=
  terminalData_of_bridge_of_inputs h2 h3 h4 h5 h11 derivationFreeDataExist structureConstantsHomogeneous

end Foliation.AllRanks.Local.TerminalCase
