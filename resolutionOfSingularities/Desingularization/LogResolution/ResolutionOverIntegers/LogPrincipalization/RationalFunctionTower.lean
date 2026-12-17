import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k]
  {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

structure TowerLevel (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (i : ℕ) where
  T : Type u
  [instField : Field T]
  [instAlgebraGroundField : Algebra k T]
  [instAlgebraBaseField : Algebra K T]
  [tow : IsScalarTower k K T]
  X : FrameOverBase B.F i T

attribute [instance] TowerLevel.instField TowerLevel.instAlgebraGroundField TowerLevel.instAlgebraBaseField TowerLevel.tow

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
