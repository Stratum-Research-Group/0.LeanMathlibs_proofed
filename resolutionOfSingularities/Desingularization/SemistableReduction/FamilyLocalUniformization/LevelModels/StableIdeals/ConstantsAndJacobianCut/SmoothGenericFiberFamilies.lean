import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFormHypotheses
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.TorusInvariantLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.HorizontalChainFamilies
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalClosureIdeal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure SmoothGenericFiberFamilyLemmas {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  os : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberValuationLemmas g
  tor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE
  seriesExpansion_exists : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE
  chainProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE
  taylorPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE
  submersion_taylor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE

structure LevelCutRefineNormalizationDescent {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  cut_at_large_level : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutOfJacobian g
  refine : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinementOfPremises g
  normalization_level_form : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g
  jacobian_colon_principal_descends : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianColonPrincipalDescends g

theorem levelFormHypotheses_of_familyLemmas_of_levelCutRefine {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (ho : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberFamilyLemmas g) (hn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCutRefineNormalizationDescent g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormHypotheses g :=
  { noMem := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chainFamiliesEmptyOfHorizontal_of_taylorMapExistsUnique g ho.os.chart_localization_premises.base ho.os.chart_localization_premises.idls ho.seriesExpansion_exists ho.chainProperties ho.taylorPt ho.submersion_taylor,
    closure_horizontal_coherent := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.horizontalClosureIdealIsCoherent g,
    cut_at_large_level := hn.cut_at_large_level,
    refine := hn.refine,
    normalization_level_form := hn.normalization_level_form,
    levelIdeal_invariant := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantLevel_of_torus g ho.tor,
    jacobian_colon_principal_descends := hn.jacobian_colon_principal_descends }

def SmoothGenericFiberFamilyLemmasOverAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberFamilyLemmas g

def LevelCutRefineNormalizationDescentOverAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCutRefineNormalizationDescent g

theorem existsBoundingIdealNear_of_familyLemmas_of_levelCutRefine (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop) (ho : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberFamilyLemmasOverAllGrounds.{u}) (hn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCutRefineNormalizationDescentOverAllGrounds.{u}) (hLevelTowerAlgClosed : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerPropertiesOfAlgClosed.{u})
    (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} T) :
    ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsBoundingIdealNear_of_valuationLemmas_of_levelForm T (fun p _ kk _ _ _ g => (ho p kk g).os)
    (fun p _ kk _ _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHypotheses_of_familyLemmas_of_levelCutRefine g (ho p kk g) (hn p kk g)) hLevelTowerAlgClosed hV

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
