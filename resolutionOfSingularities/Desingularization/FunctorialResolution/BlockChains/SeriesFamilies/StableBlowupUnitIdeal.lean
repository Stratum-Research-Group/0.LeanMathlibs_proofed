import Desingularization.SemistableReduction.SeriesFamilies.StableBlowupUnitIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableBlowupCodimConditions
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEBlowupAndUnitIdeal_of_codimLEBlowupOfStable (ha : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEBlowupOfStable k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.OneMemOfOneMemMonomialPart k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimZeroOfUnitRadius k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.CodimLEBlowupAndUnitIdeal k := by
  intro K _ _ j F W V c hW hV hI w hw
  exact ⟨ha K j F W V c hW hV hI w hw, hb K j F W V c hW hV hI w hw, hc K j F W V c hW hV hI w hw⟩

end Desingularization.SemistableReduction.BallFamilies
