import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
import Desingularization.Statements

namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_of_mem_of_isU {R : Subalgebra k K} {I : Set K} (hs : _root_.Desingularization.LogRegularModels.spanIn R I = I) {f : K} (hf : f ∈ I) (u : _root_.Desingularization.LogRegularModels.IsUnitIn R f) :
    (1 : K) ∈ I := by
  rw [← hs]
  have := smul_mem (span R I) (⟨f⁻¹, u.2.2⟩ : R) (subset_span hf)
  have e : ((⟨f⁻¹, u.2.2⟩ : R) • f : K) = 1 := by show f⁻¹ * f = 1; exact inv_mul_cancel₀ u.2.1
  rw [e] at this; exact this

variable {j : ℕ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j}

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties

