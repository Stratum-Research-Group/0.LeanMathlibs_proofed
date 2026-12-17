import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdjoinEqOfRootClose
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StarConfigurations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientSpaces
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

theorem taylorExpansion {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    TaylorExpansion k p := by
  intro K _ _ n τ hτ
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨T, hT0, hT1⟩ := exists_variable τ hτ.1 hτ.2
  exact ⟨T, hT0, hT1, fun v c hc hO g I => taylor_bound v τ T hT0 hT1 c hc hO g I⟩

theorem basis_exists {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ambientEmbedding k) (h4 : AmbientSpaces k fun Ω _ _ w => LocalUniformization.LocalUniformizationOfSeparable k Ω w p) : ExistsAdaptedBasis k p := by
  intro K _ _ v hfin hthick c hc
  obtain ⟨Ω, _, _, _, w, f, hf⟩ := hA K v
  exact adjoin_eq_of_root_close K v hthick c hc w f hf (h4 Ω w)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
