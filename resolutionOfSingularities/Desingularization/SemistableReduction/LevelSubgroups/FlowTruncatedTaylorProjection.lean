import Desingularization.SemistableReduction.LevelSubgroups.FrameMonomial
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (B : FormalGaFlow U)

lemma coeff_zero_flowOnAlgebra (y : U.AA) : PowerSeries.coeff 0 (flowOnAlgebra U B y) = y :=
  Subtype.ext (by rw [coe_coeff_flowOnAlgebra, B.zero])

lemma flowOnAlgebra_axisCoord : flowOnAlgebra U B B.b = PowerSeries.C B.b + PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowOnAlgebra, B.b_mov, map_add, PowerSeries.map_C, PowerSeries.map_X]; rfl

lemma coeff_flowOnAlgebra_coeff_flowOnAlgebra (y : U.AA) (l m : ℕ) : PowerSeries.coeff l (flowOnAlgebra U B (PowerSeries.coeff m (flowOnAlgebra U B y))) =
    ((l + m).choose l : U.AA) * PowerSeries.coeff (l + m) (flowOnAlgebra U B y) := by
  apply Subtype.ext
  have e : PowerSeries.coeff m (flowOnAlgebra U B y) = ⟨PowerSeries.coeff m (B.ψ y), (B.mem y m).1⟩ :=
    Subtype.ext (coe_coeff_flowOnAlgebra U B y m)
  rw [coe_coeff_flowOnAlgebra, e, B.iter y l m, MulMemClass.coe_mul, coe_coeff_flowOnAlgebra]
  simp

lemma sub_truncatedTaylorProjection (q : ℕ) (hq : 0 < q) (x : U.AA) : x - truncatedTaylorProjection (flowOnAlgebra U B) B.b q x =
    -∑ n ∈ Finset.Ico 1 q, PowerSeries.coeff n (flowOnAlgebra U B x) * (-B.b) ^ n := by
  rw [truncatedTaylorProjection, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, coeff_zero_flowOnAlgebra]
  ring

lemma norm_truncatedTaylorProjection_le_one (q : ℕ) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) :
    ‖((truncatedTaylorProjection (flowOnAlgebra U B) B.b q x : U.AA) : P)‖ ≤ 1 := by
  rw [truncatedTaylorProjection]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow, coe_coeff_flowOnAlgebra]
  have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
    rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]; exact B.b_le
  exact mul_le_one₀ ((B.mem x n).2.trans hx) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hb)

lemma coeff_flow_truncatedTaylorProjection_eq_zero (N : ℕ) (x : U.AA) (n : ℕ) (hn0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (B.ψ (truncatedTaylorProjection (flowOnAlgebra U B) B.b (p ^ N) x)) = 0 := by
  rw [← coe_coeff_flowOnAlgebra, coeff_truncatedTaylorProjection_eq_zero p (flowOnAlgebra U B) B.b (flowOnAlgebra_axisCoord U B) (coeff_flowOnAlgebra_coeff_flowOnAlgebra U B) N n hn0 hn x]
  rfl

end

end Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
