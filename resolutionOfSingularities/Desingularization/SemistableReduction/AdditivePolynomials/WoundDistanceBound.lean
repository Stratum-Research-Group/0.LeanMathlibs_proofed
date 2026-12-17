import Desingularization.SemistableReduction.AdditivePolynomials.WoundMatrixDistance
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

theorem distanceBoundOfWound_of_existsRescaledUltralimit {p : ℕ} [Fact p.Prime] (hC : ExistsRescaledUltralimit.{u}) (hP : UnitriangularNormLeOneOfWound.{u} p) :
    DistanceBoundOfWound.{u} p := by
  intro E _ _ _ F hW e
  by_contra h
  have key : ∀ n : ℕ, ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H)
      (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ),
      (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) ∧ (∀ x, x ∈ F.B ∨ x ∈ F.P → T₁ x = T₂ x) ∧ 0 ≤ μ ∧
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) ∧
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) ∧
      MatrixDistLe (F.M.map T₁) (F.M.map T₂) (Real.exp (1 / ((n : ℝ) + 1))) ∧
      ¬ MatrixDistLe (F.M.map T₁) (F.M.map T₂) (Real.exp (((n : ℝ) + 1) * μ)) := by
    intro n
    by_contra hn
    apply h
    refine ⟨(n : ℝ) + 1, 1 / ((n : ℝ) + 1), by positivity, by positivity, ?_⟩
    intro H _ _ T₁ T₂ b₁ b₂ μ hiso hag hμ ha1 ha2 hw
    by_contra hnw
    exact hn ⟨H, inferInstance, inferInstance, T₁, T₂, b₁, b₂, μ, hiso, hag, hμ, ha1, ha2, hw, hnw⟩
  choose H i1 i2 T₁ T₂ b₁ b₂ μ hpr using key
  exact false_of_matrixDistLe_of_not_matrixDistLe hC hP F hW H T₁ T₂ b₁ b₂ μ (fun n => (hpr n).1) (fun n => (hpr n).2.1)
    (fun n => (hpr n).2.2.1) (fun n => (hpr n).2.2.2.1) (fun n => (hpr n).2.2.2.2.1)
    (fun n => (hpr n).2.2.2.2.2.1) (fun n => (hpr n).2.2.2.2.2.2)

end Desingularization.SemistableReduction.AdditivePolynomials
