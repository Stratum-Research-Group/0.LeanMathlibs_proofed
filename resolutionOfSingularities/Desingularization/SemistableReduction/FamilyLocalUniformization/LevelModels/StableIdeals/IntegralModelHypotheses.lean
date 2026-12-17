import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SncBelowStrata
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableIdealDescent
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocusReductions
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure IntegralModelHypotheses {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE
  idls : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE
  normalizedBlowupProperties : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE
  nbl2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty g.vE
  model : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE
  valuation_point : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties g.vE
  tubeTopology : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology g.vE
  goodOpen : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.GoodLocusIsOpen g.vE
  stableOps : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations g.vE
  locEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization g.vE
  localizationProperties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizationProperties g.vE
  seeCalc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE
  logSee : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsMonomialBlowupOnGoodLocus g.vE
  locusIdl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen g.vE

structure LevelStructureModelSemistableConditions {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  levelTowerProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerProperties g
  modelBack : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealDescendsFromModel g.vE
  build : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModelWithGoodSetOfPremises g
  lb : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EquivalentUnitIdealOfSemistableCenterOnLogBlowup g

def IntegralModelHypothesesForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypotheses g
def LevelStructureModelSemistableForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStructureModelSemistableConditions g

theorem strictSemistableOfAlgClosed_of_levelStructureModelSemistable (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStructureModelSemistableForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u} :=
  fun p _ kk _ _ _ g _ hr hg =>
    have o := hs p kk g
    have l := hk p kk g
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictResolution_of_strictInduction g hr hg l.levelTowerProperties ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantOpenIsLevelFrame p kk, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strataFinite_of_isAlgClosed p kk, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumClosureCut_of_isAlgClosed p kk, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.multiplicityOneBelowStratum_of_isAlgClosed p kk⟩
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictSemistableOfStableGoodIdeal_of_mulStableIdealProperties g.vE o.seeCalc o.logSee (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.modelOfStableIdealIsFrame_of_existsLocalization g.vE o.var o.normalizedBlowupProperties o.locEx)
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.blowupLocalizationProperties_of_stableIdealDescendsFromModel g.vE o.base o.var o.normalizedBlowupProperties o.model o.tubeTopology o.localizationProperties l.modelBack)
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mulStableIdealProperties_of_stableUnderIdealOperations g.vE o.base o.var o.idls o.normalizedBlowupProperties o.nbl2 o.model o.stableOps) o.valuation_point)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelModelExistsOfLinks_of_existsLevelModelWithGoodSetOfPremises g (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsStableIdealOfGoodLocus_of_goodAndSemistableLociOpen g o.locusIdl) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodIndependentOfUniformizer g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusIsVariety_of_goodLocusIsOpen g o.var o.idls o.model o.goodOpen)
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelLocalizedChain_of_isAlgClosed p kk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialIdealClosure_isStable p kk) l.build)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sncBelowStrataExists p kk)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stableGoodIdealOfSncModelOfLinks_of_valuativeCenterHypotheses g ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCenterOnBlowup_of_modelProperties g o.model, l.lb, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.unitIdealDetectedAtGoodCenter_of_principalizationRelation g o.normalizedBlowupProperties o.seeCalc, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerOnLevelUnique kk g, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerOnLevelVertical kk g,
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normMaxAttainedAtCenter kk g, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.blowupOpenInvariant kk⟩)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
