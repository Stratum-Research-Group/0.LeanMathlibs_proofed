import Desingularization.SemistableReduction.SemistableReductionOfLocalUniformization
import Desingularization.SemistableReduction.Defectless.FiniteIntegralClosureTransfer

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem gaussRing_hasNoDefect : GaussRingIntegralClosureFiniteOfCharZero.{u} := fun _ _ _ _ g _ =>
  NoDefectGalois.noDefect_of_natCast g.vE g.ground.1 (rankOneBase_valuation_natCast g)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
