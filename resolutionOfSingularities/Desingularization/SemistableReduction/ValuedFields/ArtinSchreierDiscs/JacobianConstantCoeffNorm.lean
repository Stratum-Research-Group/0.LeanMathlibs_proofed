import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem norm_constantCoeff_jacobian {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hHomsAgreeOnBase : HomsAgreeOnBase k p) (hFI : InjectiveOfFlat k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) (hF : Frame k p v t s) (Y : ChartDatum p η t (j + 1) hj .flat) :
    GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian Y.β') := by
  have hbig : LargeAction k P := Y.T.big
  have hbase := (hHomsAgreeOnBase K P v η hF.vff hF.thick hη n t (j + 1) hj Y.S hbig hF.sep).2.1
  exact (hFI K P v η hF.vff hF.thick hη n t (j + 1) hj Y.S Y.w Y.β' hbig hbase Y.st).1

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
