import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSemistableBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem idealPow_zero (π : IdealSheaf vk K) : idealPow π 0 = fun R : Subalgebra vk.integer K => (R : Set K) := by
  funext R
  ext x
  simp only [idealPow, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem hasLogCoordinates_congr {π π' : IdealSheaf vk K} {R : Subalgebra vk.integer K} (e : π R = π' R) : HasLogCoordinates π R ↔ HasLogCoordinates π' R := by
  unfold HasLogCoordinates
  rw [e]

theorem continuous_idealNorm {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {σ : IdealSheaf vk K} (h1 : IsCoherentIdealSheaf F.X σ) (h2 : IsCosupportedIn F.X σ F.π) :
    @Continuous _ _ F.normTopology _ (idealNorm F.X σ) :=
  continuous_iInf_dom (i := ⟨σ, h1, h2⟩) continuous_induced_dom

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSemistableBlowup
