import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalResolutionFromStability
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness

theorem termMemMonomialIdealImpliesFace : TermMemMonomialIdealImpliesFace.{u} := by
  intro kk _ g B K _ _ L A' r s m t e z h S hS 𝔞 h𝔞 hid q hq hmem
  have C := chartHypotheses_of_isLogChartWith L h hS
  exact exists_unitFace_pairMul_mem_of_monomialTerm_mem C.mon C.ind ⟨h𝔞, hid⟩ C.le C.flat C.loc hq hmem

end Desingularization.SemistableReduction.LevelIdeals
