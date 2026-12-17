import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GoodOfTorificBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PrincipalIdealProducts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma idealMul_eq_span_mul (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealMul I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold idealMul span
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

lemma span_coe_submodule (R : Subalgebra vk.integer K) (N : Submodule R K) : Submodule.span R (N : Set K) = N :=
  Submodule.span_eq N

lemma idealMul_idealPow_idealMul_eq_pow_succ (P T : IdealSheaf vk K) (d : ℕ) (R : Subalgebra vk.integer K) :
    idealMul (idealPow P d) (idealMul P T) R = idealMul (idealPow P (d + 1)) T R := by
  rw [idealMul_eq_span_mul, idealMul_eq_span_mul, idealMul_eq_span_mul]
  unfold idealPow
  rw [span_coe_submodule, span_coe_submodule, span_coe_submodule, pow_succ, mul_assoc]

lemma mem_idealMul_iff_of_principal (P T : IdealSheaf vk K) (R : Subalgebra vk.integer K) (g : K) (S : Set K)
    (hP : P R = span R {g}) (hT : T R = span R S) (x : K) :
    x ∈ idealMul P T R ↔ ∃ t ∈ T R, g * t = x := by
  rw [idealMul_eq_span_mul, hP, hT]
  unfold span
  rw [span_coe_submodule, span_coe_submodule]
  exact Submodule.mem_span_singleton_mul

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PrincipalIdealProducts
