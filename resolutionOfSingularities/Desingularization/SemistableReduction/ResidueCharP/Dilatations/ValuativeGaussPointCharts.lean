import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

noncomputable abbrev mulAddUniformizerPowIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul J (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M))

structure LocalizedModelFrame {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J b : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K) (M : ℕ) where
  F2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE A.K A.j
  c2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F2 F2.X
  pp2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F2
  FP : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE A.K A.j
  cP : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain FP FP.X
  ppP : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal FP
  loc2 : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization A.F F2 A.c c2 (mulAddUniformizerPowIdeal A J b M)
  X2 : F2.X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (mulAddUniformizerPowIdeal A J b M)
  locP : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization F2 FP c2 cP Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal
  XP : FP.X = {R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (mulAddUniformizerPowIdeal A J b M) | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M) R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety b R}

end Desingularization.SemistableReduction.LevelIdeals
