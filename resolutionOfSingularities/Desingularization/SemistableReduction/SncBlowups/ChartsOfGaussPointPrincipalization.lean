import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.RefinementOfSmallerCodim
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
universe u

theorem NormalCrossingsModels.isPrincipalAt_pullback_of_mem_normalizedBlowup {k : Type u} [Field k] (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (A : LocalizedFrame k) {I J : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hIs : A.IsStable I) (hJ : ∀ R ∈ A.space, IsPrincipalAt J R) {R' : Subalgebra k A.K} (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I)
    (hloc : BirationalAlgebra.IsLocalSubalgebra R') : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) R' := by
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var A.F.var hIs.1.1).2.1.1 R' hR'
  obtain ⟨g, hg⟩ := hJ R₀ hR₀
  refine ⟨g, ?_⟩
  rw [hI.pull_at A.F.var hR₀ hloc hd, hg, Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le hd.1]

theorem NormalCrossingsModels.linearIndependent_const_fin_one {x : ℝ} (hx : x ≠ 0) : LinearIndependent ℚ (fun _ : Fin 1 => x) :=
  linearIndependent_unique_iff.2 hx

end Desingularization.SemistableReduction.SingularLocusIdeals
