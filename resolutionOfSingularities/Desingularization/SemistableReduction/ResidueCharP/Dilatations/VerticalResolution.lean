import Desingularization.SemistableReduction.ResidueCharP.Dilatations.InducedFamilies
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

structure ResidueReductionProperties [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop where
  loc : LevelPointsAreLocal g
  resField : ExistsResidueMap g
  hExistsResidueFrame : ExistsResidueFrame g
  hExistsInducedFamilies : ExistsInducedFamilies g
  hResidueMovesCommute : ResidueMovesCommute g
  unitRadius_logSubmersive : UnitRadiusLogSubmersive g
  hIdlOK : MonomialIdealsCoherentStable g
  hDeltaIdealStable : DeltaIdealStable g
  hVerticalResolution : VerticalResolutionHypotheses g
  sStOps : IsGoodIdealClosedUnderOps g
  clGd : ClosureIsGoodIdeal g
  hPreimageIntegralClosureGood : PreimageIntegralClosureGood g
  hExistsLogGoodDilatation : ExistsLogGoodDilatation g
  jMonoV : DilatationIdealMonomial g

theorem verticalResolutionLemma_of_residueReductionProperties [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (h : ResidueReductionProperties g) (hA : Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk) (hE : ExistsStableIdealSncMonomial kk) (hAu : StableBoundaryPowMulIntegralClosure kk) : VerticalResolutionLemma g :=
  verticalResolutionLemma_of_restriction_of_dilatation g h.loc h.resField (verticalRestriction_of_frame_family_comm_unit g h.hExistsResidueFrame h.hExistsInducedFamilies h.hResidueMovesCommute h.unitRadius_logSubmersive) h.hDeltaIdealStable h.hVerticalResolution hA hE
    (verticalDilatation_of_monomial g h.sStOps h.clGd h.hIdlOK h.hPreimageIntegralClosureGood hAu h.hExistsLogGoodDilatation h.jMonoV)

end Desingularization.SemistableReduction.LevelIdeals
