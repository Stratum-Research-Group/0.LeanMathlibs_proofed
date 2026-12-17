import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelStratumIdeal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem stratum_descends_of_hasLogCoordinates : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u} := by
  intro p _ kk _ _ _ g K _ _ L R hF hV hP hGL hpt
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumDescends_of_levelStratumIdealPrime p L R hF hV hP hGL (hpt L le_rfl) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdealPrime_of_isPoint p L R hF hV hP hGL (hpt L le_rfl))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialMemStratumSpan_of_isPoint p L R hF hV hP hGL hpt)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
