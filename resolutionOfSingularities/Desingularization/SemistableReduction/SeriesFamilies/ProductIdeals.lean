import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
import Desingularization.SemistableReduction.SeriesFamilies.TorificationBlowupOnWall
namespace Desingularization.SemistableReduction.BallFamilies.MulIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mulIdeal_eq_span_mul (I J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold mulIdeal Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma span_coe_eq (R : Subalgebra k K) (N : Submodule R K) : Submodule.span R (N : Set K) = N :=
  Submodule.span_eq N

lemma mulIdeal_powIdeal_mulIdeal_eq_succ (P T : Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ) (R : Subalgebra k K) :
    mulIdeal (powIdeal P d) (mulIdeal P T) R = mulIdeal (powIdeal P (d + 1)) T R := by
  rw [mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, mulIdeal_eq_span_mul]
  unfold powIdeal
  rw [span_coe_eq, span_coe_eq, span_coe_eq, pow_succ, mul_assoc]

lemma mem_mulIdeal_iff_of_span_singleton (P T : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (g : K) (S : Set K)
    (hP : P R = Desingularization.LogRegularModels.spanIn R {g}) (hT : T R = Desingularization.LogRegularModels.spanIn R S) (x : K) :
    x ∈ mulIdeal P T R ↔ ∃ t ∈ T R, g * t = x := by
  rw [mulIdeal_eq_span_mul, hP, hT]
  unfold Desingularization.LogRegularModels.spanIn
  rw [span_coe_eq, span_coe_eq]
  exact Submodule.mem_span_singleton_mul

end Desingularization.SemistableReduction.BallFamilies.MulIdeal
