import Desingularization.SemistableReduction.ResidueCharP.Dilatations.Separation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.FrameResolution
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure StrataInductionProperties {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop where
  s1 : ExistsLevelGoodLocus g
  gmod0 : NormalizedBlowupIsGoodLocusModel g
  sep : SeparationExists g
  glue : DilatationAfterSeparation g
  strat : ExistsStratumAbove g
  cl : ClosureIdealCoherentStable g
  gup : GoodPointLiftsToGModel g
  nm : NormLtOneIff g
  pos : NormPosOfStable g
  seeGood : StableIdealBoundsUnitAtGoodCenter g

end Desingularization.SemistableReduction.LevelIdeals
