import Desingularization.LogResolution.AdditivePolynomials.FrameMonomial
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

lemma coeff_zero_flowAffinoid (y : U.AA) : PowerSeries.coeff 0 (flowAffinoid U B y) = y :=
  Subtype.ext (by rw [coe_coeff_flowAffinoid, B.zero])

lemma flowAffinoid_axisCoordinate : flowAffinoid U B B.b = PowerSeries.C B.b + PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowAffinoid, B.b_mov, map_add, PowerSeries.map_C, PowerSeries.map_X]; rfl

lemma coeff_flowAffinoid_coeff_flowAffinoid (y : U.AA) (l m : ℕ) : PowerSeries.coeff l (flowAffinoid U B (PowerSeries.coeff m (flowAffinoid U B y))) =
    ((l + m).choose l : U.AA) * PowerSeries.coeff (l + m) (flowAffinoid U B y) := by
  apply Subtype.ext
  have e : PowerSeries.coeff m (flowAffinoid U B y) = ⟨PowerSeries.coeff m (B.ψ y), (B.mem y m).1⟩ :=
    Subtype.ext (coe_coeff_flowAffinoid U B y m)
  rw [coe_coeff_flowAffinoid, e, B.iter y l m, MulMemClass.coe_mul, coe_coeff_flowAffinoid]
  simp

lemma sub_truncatedTaylorProjection (q : ℕ) (hq : 0 < q) (x : U.AA) : x - truncatedTaylorProjection (flowAffinoid U B) B.b q x =
    -∑ n ∈ Finset.Ico 1 q, PowerSeries.coeff n (flowAffinoid U B x) * (-B.b) ^ n := by
  rw [truncatedTaylorProjection, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, coeff_zero_flowAffinoid]
  ring

lemma norm_truncatedTaylorProjection_le_one (q : ℕ) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) :
    ‖((truncatedTaylorProjection (flowAffinoid U B) B.b q x : U.AA) : P)‖ ≤ 1 := by
  rw [truncatedTaylorProjection]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow, coe_coeff_flowAffinoid]
  have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
    rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]; exact B.b_le
  exact mul_le_one₀ ((B.mem x n).2.trans hx) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hb)

lemma coeff_flow_truncatedTaylorProjection_eq_zero (N : ℕ) (x : U.AA) (n : ℕ) (hn0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (B.ψ (truncatedTaylorProjection (flowAffinoid U B) B.b (p ^ N) x)) = 0 := by
  rw [← coe_coeff_flowAffinoid, coeff_apply_truncatedTaylorProjection_eq_zero p (flowAffinoid U B) B.b (flowAffinoid_axisCoordinate U B) (coeff_flowAffinoid_coeff_flowAffinoid U B) N n hn0 hn x]
  rfl

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
