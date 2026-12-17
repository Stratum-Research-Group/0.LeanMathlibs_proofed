import Desingularization.SemistableReduction.LevelSubgroups.BinomialResidueEstimates
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma hasResidueFlowAt_add_comp_pointOfLift (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (hga : IsLiftOfGaAction K' CC D) {t t'' s : P} (ht : ‖t‖ ≤ 1)
    (ht'' : ‖t''‖ ≤ 1) (hs : ‖s‖ ≤ 1) (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hgx : ∀ y : CC, g y = pointOfLift hφ t ht y) (hgs : g s = t'') :
    HasResidueFlowAt D (t + t'') (((g : P →ₐ[k] P) : P →+* P).comp (pointOfLift hφ s hs)) := by
  classical
  intro y hy
  obtain ⟨F, hF⟩ := hga.fin y hy
  obtain ⟨A, hA⟩ := hasResidueFlowAt_pointOfLift hφ hs y hy
  set M1 := max A (F + 1) with hM1
  have hB : ∀ m, ∃ B, ∀ L, B ≤ L →
      ‖pointOfLift hφ t ht (D m y) - ∑ l ∈ Finset.range L, (D l (D m y) : P) * t ^ l‖ < 1 :=
    fun m => hasResidueFlowAt_pointOfLift hφ ht (D m y) (hga.le m y hy).1
  choose B hB using hB
  set L := F + 1 + ∑ m ∈ Finset.range M1, B m with hL
  have hBL : ∀ m ∈ Finset.range M1, B m ≤ L := fun m hm =>
    le_trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) hm) (Nat.le_add_left _ _)
  refine ⟨F + 1, fun M hM => ?_⟩
  have hd1 : ∀ n, ‖(D n y : P)‖ ≤ 1 := fun n => (hga.le n y hy).1
  have ht2 : ‖t + t''‖ ≤ 1 := norm_add_le_of_le ht ht''
  have c1 : ‖g (pointOfLift hφ s hs y) - ∑ m ∈ Finset.range M1, g (D m y) * t'' ^ m‖ < 1 := by
    have := hA M1 (le_max_left _ _)
    have e : ∑ m ∈ Finset.range M1, g (D m y) * t'' ^ m =
        g (∑ m ∈ Finset.range M1, (D m y : P) * s ^ m) := by
      simp [map_sum, map_mul, map_pow, hgs]
    rw [e, ← map_sub, hg]; exact this
  have c2 : ‖∑ m ∈ Finset.range M1, g (D m y) * t'' ^ m -
      ∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, (D l (D m y) : P) * t ^ l * t'' ^ m‖ < 1 := by
    refine norm_sum_sub_sum_lt_one _ _ _ fun m hm => ?_
    rw [← Finset.sum_mul, hgx]
    exact norm_mul_sub_mul_lt_one (hB m L (hBL m hm)) (norm_pow_le_one ht'' m)
  set T : ℕ × ℕ → P := fun q => ((q.1 + q.2).choose q.1 : P) * (D (q.1 + q.2) y : P) * t ^ q.1 * t'' ^ q.2
    with hT
  have c3 : ‖∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, (D l (D m y) : P) * t ^ l * t'' ^ m -
      ∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, T (l, m)‖ < 1 := by
    refine norm_sum_sub_sum_lt_one _ _ _ fun m _ => norm_sum_sub_sum_lt_one _ _ _ fun l _ => ?_
    have hi := hga.iter l m y hy
    have hi' : ‖(D l (D m y) : P) - ((l + m).choose l : P) * (D (l + m) y : P)‖ < 1 := by
      simpa using hi
    have e : (D l (D m y) : P) * t ^ l * t'' ^ m - T (l, m) =
        ((D l (D m y) : P) - ((l + m).choose l : P) * (D (l + m) y : P)) * (t ^ l * t'' ^ m) := by
      simp only [hT]; ring
    rw [e, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) hi'
    rw [norm_mul]; exact mul_le_one₀ (norm_pow_le_one ht l) (norm_nonneg _) (norm_pow_le_one ht'' m)
  have e4 : ∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, T (l, m) =
      ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with q.1 + q.2 ≤ F, T q +
      ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with ¬ (q.1 + q.2 ≤ F), T q := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_product_right]
  have hbin : ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with q.1 + q.2 ≤ F, T q =
      ∑ n ∈ Finset.range (F + 1), (D n y : P) * (t + t'') ^ n :=
    sum_choose_mul_pow_eq_sum_add_pow (fun n => (D n y : P)) t t'' (by omega) (by omega)
  have c4 : ‖∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, T (l, m) -
      ∑ n ∈ Finset.range (F + 1), (D n y : P) * (t + t'') ^ n‖ < 1 := by
    rw [e4, hbin, add_sub_cancel_left]
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun q hq => ?_
    simp only [Finset.mem_filter] at hq
    simp only [hT]
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := IsUltrametricDist.norm_natCast_le_one P ((q.1 + q.2).choose q.1)
    have h2 := hF (q.1 + q.2) (by omega)
    have h3 := norm_pow_le_one ht q.1
    have h4 := norm_pow_le_one ht'' q.2
    calc _ ≤ 1 * ‖(D (q.1 + q.2) y : P)‖ * 1 * 1 := by gcongr
      _ < 1 := by simpa using h2
  have c5 : ‖∑ n ∈ Finset.range (F + 1), (D n y : P) * (t + t'') ^ n -
      ∑ n ∈ Finset.range M, (D n y : P) * (t + t'') ^ n‖ < 1 := by
    rw [← Finset.sum_range_add_sum_Ico _ hM, sub_add_cancel_left, norm_neg]
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one ht2 n)) (hF n (by omega))
  show ‖g (pointOfLift hφ s hs y) - _‖ < 1
  exact norm_sub_lt_one_trans c1 (norm_sub_lt_one_trans c2 (norm_sub_lt_one_trans c3 (norm_sub_lt_one_trans c4 c5)))

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
