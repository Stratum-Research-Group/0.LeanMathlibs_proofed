import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.BaseCoordInModel
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion

theorem initialCoordsPBasis_of_baseMapHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatBaseMapEtaleInjective k p) : InitialCoordsPBasis k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr _ Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hB := (hBaseMapHomogeneous K P v η hfr.vff hfr.thick hv n t (j + 1) hj Y.S Y.T.big hfr.sep).2.1
  have hJ := (hFI K P v η hfr.vff hfr.thick hv n t (j + 1) hj Y.S Y.w Y.β' Y.T.big hB Y.st).1
  exact ⟨coordInCoeffField Y, fun m => rfl, taylorImmediate_coordInCoeffField Y, exists_eq_sum_basisMonomial_coordInCoeffField Y (taylorImmediate_coordInCoeffField Y) hJ⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
