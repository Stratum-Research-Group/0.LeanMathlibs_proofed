import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.OpenSubspaceSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isAdmissibleIdeal_of_subset {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} {J : IdealSheaf vk K} (h : F.IsAdmissibleIdeal W J) (hVW : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A hA hAV => h.1 A hA (hAV.trans hVW), fun A hA hAi hAV => h.2.1 A hA hAi (hAV.trans hVW),
    fun R hR => h.2.2 R (hVW hR)⟩

theorem isUnitIn_of_one_mem_radical {R : Subalgebra vk.integer K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ radical R {m}) : IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
  rw [Subalgebra.smul_def] at ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨hm, hm0, ?_⟩
  have : m⁻¹ = (a : K) := (eq_inv_of_mul_eq_one_left ha).symm
  rw [this]
  exact a.2

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
