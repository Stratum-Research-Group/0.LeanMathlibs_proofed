import Desingularization.SemistableReduction.CubeCharts.UniformizerIdealOfNormalization
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ProductCubeProperties
namespace Desingularization.SemistableReduction.CubeTranslations.NormalizationOfCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.NormalizationOfCharts.exists_uniformizerIdeal_eq_spanIn (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {R : Subalgebra k A.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) :
    ∃ p : A.K, ∀ S : Subalgebra k A.K, IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R → A.uniformizerIdeal S = Desingularization.LogRegularModels.spanIn S {p} := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  obtain ⟨p, hp⟩ := A.pp R₀ hR₀
  refine ⟨p, fun S hS hSR => ?_⟩
  have hd' : Desingularization.LogRegularModels.Dominates S R₀ := ⟨hd.1.trans hSR.1, hd.2.trans hSR.2⟩
  show Desingularization.LogRegularModels.pullback A.F.X A.F.π S = _
  rw [L.idls.pull_at A.F.var hR₀ hS hd', hp, spanIn_spanIn hd'.1]
end Desingularization.SemistableReduction.CubeTranslations.NormalizationOfCharts
