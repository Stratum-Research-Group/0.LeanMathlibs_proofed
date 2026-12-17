import Desingularization.LogResolution.LocalizedFrames.PatchingAndCharts
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.FrameTowers
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j)
def IsCenterOnNormalizedBlowup (s : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) : Prop := R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s ∧ w.HasCenter R
end
section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def weightIdeal (i : K →ₐ[k] K') (μ : K') (l : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K' := fun R => Desingularization.LogRegularModels.spanIn R {f | f ∈ R ∧ ∃ g, f = i g * μ ^ l}
def torificIdeal (i : K →ₐ[k] K') (μ : K') (M : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K' := fun R => Desingularization.LogRegularModels.spanIn R
  {f | ∃ a : Fin M → K', (∀ l : Fin M, a l ∈ weightIdeal i μ (l : Fin M).1 R) ∧ f = ∏ l, a l}
end
end Desingularization.LogResolution.FrameTowers
