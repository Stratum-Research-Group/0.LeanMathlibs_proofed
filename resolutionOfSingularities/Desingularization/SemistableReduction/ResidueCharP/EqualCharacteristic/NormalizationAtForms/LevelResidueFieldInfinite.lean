import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelProperties
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem levelResidueFieldInfinite : LevelResidueFieldInfinite.{u} := fun kk _ _ g L n => by
  haveI : Infinite kk := IsAlgClosed.instInfinite
  exact DiscreteSubfield.exists_valuation_eq_one_pairwise_sub L n

end Desingularization.SemistableReduction.LevelIdeals
