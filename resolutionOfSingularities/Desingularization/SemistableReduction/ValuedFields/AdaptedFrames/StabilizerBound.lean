import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientClosure
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, algebraEquiv U δ)

include hiso in
lemma seriesSum_norm_le (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) : ‖(extensionSum U E hE y : P)‖ ≤ 1 := by
  simp only [extensionSum]
  push_cast
  exact norm_sum_le _ _ zero_le_one fun δ hδ => by rw [hiso δ ((mem_extension U E hE).1 hδ)]; exact hy

include hiso in
theorem stabilizer_le {χ : U.AA} (hχ1 : ‖(χ : P)‖ ≤ 1) (hχ : extensionSum U E hE χ = 1) (f : U.OO) (hf : ‖f‖ ≤ 1)
    (hfix : ∀ δ ∈ E, ∃ Δ, U.IsExtension δ Δ ∧ Δ f = f) :
    ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c i : series j P) ∧ (m i : P) ∈ extensionCoefficient U E ∧ ‖(m i : P)‖ ≤ 1) ∧
      ‖f - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 := by
  classical
  obtain ⟨s, c, m, hc, hm, happ⟩ := exists_approximation U f hf
  choose! Δ hΔ hΔf using hfix
  refine ⟨s, c, fun i => extensionSum U E hE (χ * m i), fun i => ⟨hc i, (mem_completion U E _).2 fun δ hδ =>
    seriesSum_inv U E hE hδ _, seriesSum_norm_le U E hE hiso _ (by
      push_cast; rw [norm_mul, hm.1 i, mul_one]; exact hχ1)⟩, ?_⟩
  set g := ∑ i, U.jO (c i) * U.jA (m i) with hg
  have hf_eq : f = ∑ δ ∈ seriesExtensionField U E hE, Δ δ (U.jA χ * f) := by
    have : ∀ δ ∈ seriesExtensionField U E hE, Δ δ (U.jA χ * f) = U.jA (δ χ) * f := by
      intro δ hδ
      have hδE := (mem_extension U E hE).1 hδ
      rw [map_mul, (hΔ δ hδE).2.1, hΔf δ hδE]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum]
    change f = U.jA (extensionSum U E hE χ) * f
    rw [hχ, map_one, one_mul]
  have hsum2 : ∑ i, U.jO (c i) * U.jA (extensionSum U E hE (χ * m i)) =
      ∑ δ ∈ seriesExtensionField U E hE, ∑ i, U.jO (c i) * U.jA (δ (χ * m i)) := by
    simp only [extensionSum, map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum2]
  conv_lhs => rw [hf_eq]
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_lt _ _ one_pos fun δ hδ => ?_
  have hδE := (mem_extension U E hE).1 hδ
  obtain ⟨hΔn, hΔA, cΔ, hcΔ, hΔO⟩ := hΔ δ hδE
  choose c' hc'1 hc'2 using fun i => hΔO (c i)
  have e : Δ δ (U.jA χ * f) - ∑ i, U.jO (c i) * U.jA (δ (χ * m i)) =
      Δ δ (U.jA χ * (f - g)) + ∑ i, U.jO (c' i - c i) * U.jA (δ (χ * m i)) := by
    rw [mul_sub, map_sub, hg, Finset.mul_sum, map_sum]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ i, Δ δ (U.jA χ * (U.jO (c i) * U.jA (m i))) = U.jO (c' i) * U.jA (δ (χ * m i)) := by
      intro i
      rw [show U.jA χ * (U.jO (c i) * U.jA (m i)) = U.jO (c i) * U.jA (χ * m i) by rw [map_mul]; ring,
        map_mul, hc'1 i, hΔA]
    simp only [this]
    ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [hΔn]
    calc ‖U.jA χ * (f - g)‖ ≤ ‖U.jA χ‖ * ‖f - g‖ := norm_mul_le _ _
      _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right ((norm_lift_le U χ).trans hχ1) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact happ
  · refine norm_sum_lt _ _ one_pos fun i _ => ?_
    calc ‖U.jO (c' i - c i) * U.jA (δ (χ * m i))‖ ≤ ‖U.jO (c' i - c i)‖ * ‖U.jA (δ (χ * m i))‖ :=
          norm_mul_le _ _
      _ ≤ max cΔ 0 * 1 := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (le_max_right _ _)
          · rw [norm_integralLift]
            refine (hc'2 i).trans ?_
            rcases le_or_gt cΔ 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h (supNorm_nonneg _)).trans (le_max_right _ _)
            · rw [max_eq_left h.le]
              exact mul_le_of_le_one_right h.le (supNorm_le (hc i))
          · refine (norm_lift_le U _).trans ?_
            rw [hiso δ hδE]
            push_cast; rw [norm_mul, hm.1 i, mul_one]; exact hχ1
      _ < 1 := by rw [mul_one]; exact max_lt hcΔ one_pos

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
