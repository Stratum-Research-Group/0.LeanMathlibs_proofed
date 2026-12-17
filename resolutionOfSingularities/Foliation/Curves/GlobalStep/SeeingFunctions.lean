import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.StrongSeeing
import Foliation.Curves.GlobalStep.BlowupSeesMinimum
import Foliation.Curves.GlobalStep.ImprovingStructures

namespace Foliation.Curves.GlobalStep

universe u

theorem localEquationValueOfPresentation : LocalEquationValueOfPresentation.{u} := Seeing.localEquationValueOfPresentation
theorem strongSeeingSplitsBySign : StrongSeeingSplitsBySign.{u} := Seeing.strongSeeingSplitsBySign
theorem seesPassesToDominatingNormal : SeesPassesToDominatingNormal.{u} := Seeing.seesPassesToDominatingNormal

end Foliation.Curves.GlobalStep
