import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StableIdealDescentOfLocalization
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def StarOfGoodLocusModel (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs 𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs → GoodLocusModel A L φs 𝔰 →
    LogSmoothBelow A L 𝔰 {ξ | IsStratum A L φs ξ} → Desingularization.SemistableReduction.LevelSubrings.HasStableIdealNearGoodCenters A

theorem forall_star_of_starOfGoodLocusModel (h1 : ExistsLevelGoodLocus g) (h0 : NormalizedBlowupIsGoodLocusModel g) (h3 : ExtendLogSmoothBelowStratum g) (h4 : StarOfGoodLocusModel g) : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Desingularization.SemistableReduction.LevelSubrings.HasStableIdealNearGoodCenters A := by
  classical
  intro A
  obtain ⟨L, φs, hL, hG⟩ := h1 A
  obtain ⟨𝔰, hs, hlg⟩ := exists_gModel_logSmoothBelow_of_downClosed_strata h0 h3 A L φs hL hG _ hG.fin.toFinset rfl
    (fun ξ' h' => hG.fin.mem_toFinset.1 h') (fun _ _ ξ'' hs'' _ => hG.fin.mem_toFinset.2 hs'')
  refine h4 A L φs 𝔰 hL hG hs ?_
  rw [Set.Finite.coe_toFinset] at hlg
  exact hlg

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
