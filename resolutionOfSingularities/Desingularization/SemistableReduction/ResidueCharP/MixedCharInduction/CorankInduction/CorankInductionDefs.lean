import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
abbrev InductionAt (c : ℕ) : Prop := Desingularization.SemistableReduction.LevelIdeals.CorankInductionAtCorank k Ω c
abbrev InductionBase : Prop := Desingularization.SemistableReduction.LevelIdeals.CorankInductionBase k Ω
abbrev InductionStep : Prop := Desingularization.SemistableReduction.LevelIdeals.CorankInductionStep k Ω
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
