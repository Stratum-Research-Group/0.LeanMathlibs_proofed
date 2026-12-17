import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.SmoothGenericFiberFamilies
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MatchedRefinementPerfectField
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LevelCutNormalizationDescent {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  cut_at_large_level : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutOfJacobian g
  normalization_level_form : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g
  jacobian_colon_principal_descends : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianColonPrincipalDescends g

def LevelCutNormalizationDescentOverAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCutNormalizationDescent g

theorem existsBoundingIdealNear_of_familyLemmas_of_levelCutNormalization (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop) (ho : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberFamilyLemmasOverAllGrounds.{u}) (hn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCutNormalizationDescentOverAllGrounds.{u}) (hLevelTowerAlgClosed : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerPropertiesOfAlgClosed.{u})
    (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} T) :
    ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsBoundingIdealNear_of_familyLemmas_of_levelCutRefine T ho
    (fun p _ kk _ _ _ g =>
      { cut_at_large_level := (hn p kk g).cut_at_large_level
        refine := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsMatchedRefinement_of_stableIdealNormFormula p kk g (hLevelTowerAlgClosed p kk g).ex (hLevelTowerAlgClosed p kk g).norm (ho p kk g).tor
          (ho p kk g).os.chart_localization_premises.normalizedBlowup (ho p kk g).os.chart_localization_premises.base (ho p kk g).os.chart_localization_premises.var (ho p kk g).os.chart_localization_premises.idls
        normalization_level_form := (hn p kk g).normalization_level_form
        jacobian_colon_principal_descends := (hn p kk g).jacobian_colon_principal_descends })
    hLevelTowerAlgClosed hV

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
