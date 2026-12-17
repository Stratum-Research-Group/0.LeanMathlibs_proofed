import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TaylorExpansionBounds
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseExpansion

theorem monomials_isBasis {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hHomsAgreeOnBase : HomsAgreeOnBase k p) (hFI : InjectiveOfFlat k p) : transformedBasis k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr _ Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hB := (hHomsAgreeOnBase K P v η hfr.vff hfr.thick hv n t (j + 1) hj Y.S Y.T.big hfr.sep).2.1
  have hJ := (hFI K P v η hfr.vff hfr.thick hv n t (j + 1) hj Y.S Y.w Y.β' Y.T.big hB Y.st).1
  exact ⟨parameter Y, fun m => rfl, taylor_hasBoundedCoeffs Y, span_pow_variables Y (taylor_hasBoundedCoeffs Y) hJ⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
