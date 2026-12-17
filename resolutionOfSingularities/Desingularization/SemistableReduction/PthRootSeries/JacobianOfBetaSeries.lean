import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.LineFlow
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames

theorem constNorm_jacobian_betaSeries {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatBaseMapEtaleInjective k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) (hF : StateFrame k p v t s) (Y : LevelData p η t (j + 1) hj .flat) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β') := by
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hbase := (hBaseMapHomogeneous K P v η hF.vff hF.thick hη n t (j + 1) hj Y.S hbig hF.sep).2.1
  exact (hFI K P v η hF.vff hF.thick hη n t (j + 1) hj Y.S Y.w Y.β' hbig hbase Y.st).1

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem
