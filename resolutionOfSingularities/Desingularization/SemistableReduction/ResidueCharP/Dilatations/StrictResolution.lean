import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure BasicModelPropertiesWithCalculus {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE
  idls : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE
  normalizedBlowup_properties : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE
  nbl2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty g.vE
  model : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE
  valuation_point : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties g.vE
  tubeTopology : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology g.vE
  stableOps : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations g.vE
  locEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization g.vE
  localizationProperties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizationProperties g.vE
  seeCalc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE
  logSee : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsMonomialBlowupOnGoodLocus g.vE
  standardTowerProperties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas g.vE
  calcu : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus g.vE

theorem reduction_of_basicModelPropertiesWithCalculus {kk : Type u} [Field kk] (g : RankOneBase kk) (o : BasicModelPropertiesWithCalculus g) : Desingularization.SemistableReduction.LevelSubrings.StrictSemistableOfStableGoodIdeal g.vE := by
  have hFr := Desingularization.SemistableReduction.LevelSubrings.modelOfStableIdealIsFrame_of_existsLocalization g.vE o.var o.normalizedBlowup_properties o.locEx
  have hBack := Desingularization.SemistableReduction.LevelSubrings.stableIdealDescendsFromModel_of_localizationProperties g.vE o.standardTowerProperties o.calcu o.localizationProperties
  have hFacts := Desingularization.SemistableReduction.LevelSubrings.blowupLocalizationProperties_of_stableIdealDescendsFromModel g.vE o.base o.var o.normalizedBlowup_properties o.model o.tubeTopology o.localizationProperties hBack
  have hMul := Desingularization.SemistableReduction.LevelSubrings.mulStableIdealProperties_of_stableUnderIdealOperations g.vE o.base o.var o.idls o.normalizedBlowup_properties o.nbl2 o.model o.stableOps
  exact Desingularization.SemistableReduction.LevelSubrings.strictSemistableOfStableGoodIdeal_of_mulStableIdealProperties g.vE o.seeCalc o.logSee hFr hFacts hMul o.valuation_point

end Desingularization.SemistableReduction.LevelIdeals
