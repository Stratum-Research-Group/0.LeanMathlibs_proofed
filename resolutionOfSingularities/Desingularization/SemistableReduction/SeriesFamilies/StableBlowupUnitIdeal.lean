import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.StableBlowupCodimConditions
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem codimLEBlowupAndUnitIdeal_of_codimLEBlowupOfStable (ha : Desingularization.SemistableReduction.BallFamilies.CodimLEBlowupOfStable k) (hb : Desingularization.SemistableReduction.BallFamilies.OneMemOfOneMemMonomialPart k) (hc : Desingularization.SemistableReduction.BallFamilies.CodimZeroOfUnitRadius k) :
    Desingularization.SemistableReduction.BallPresentations.CodimLEBlowupAndUnitIdeal k := by
  intro K _ _ j F W V c hW hV hI w hw
  exact ⟨ha K j F W V c hW hV hI w hw, hb K j F W V c hW hV hI w hw, hc K j F W V c hW hV hI w hw⟩

end Desingularization.SemistableReduction.BallFamilies
