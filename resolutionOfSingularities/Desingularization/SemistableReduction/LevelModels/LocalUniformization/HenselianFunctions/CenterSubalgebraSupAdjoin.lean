import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionUniquenessOnAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem centerSubalgebra_sup_adjoin_eq : CenterSubalgebraSupAdjoinEq (k := k) (Ω := Ω) := by
  intro Sg B hSg S
  have h : Sg = localizationAtCenterSubalgebra (normValuation Ω) B := SetLike.coe_injective (by rw [hSg, coe_centerSubalgebra])
  rw [h, centerSubalgebra_sup_centerSubalgebra, coe_centerSubalgebra]

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
