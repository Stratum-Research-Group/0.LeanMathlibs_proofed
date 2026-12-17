import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUp
import Desingularization.Statements

namespace Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem not_isU_locAt_of_mem {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {y : B} (hy : y ∈ q) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt B q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have hca : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (hca ▸ q.mul_mem_left a hy)

section
variable {V : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

end
end Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties

