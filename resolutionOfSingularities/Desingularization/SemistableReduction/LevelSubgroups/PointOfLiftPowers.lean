import Desingularization.SemistableReduction.LevelSubgroups.PointOfLiftDifferences
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (hCN : CC ≤ N.toSubring) (hKC : K'.toSubring ≤ CC)
  {u : P} (hu : IsGaussPointOver k (N : Set P) u)
include hφ hCN hKC hu

lemma pointOfLift_pow_sub (y : CC) (e : ℕ) :
    pointOfLift hφ u hu.1.le (y ^ p ^ e) - ((y ^ p ^ e : CC) : P) = (pointOfLift hφ u hu.1.le y - y) ^ p ^ e := by
  rw [map_pow, sub_pow_char_pow]; push_cast; rfl

lemma eq_C_of_mem_of_forall_exists_pow_eq {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (hle : P₀ ≤ K') (y : CC)
    (hy : (y : P) ∈ P₀) : φ₀ y = PowerSeries.C (y : P) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  set c' := max c 0
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc1 one_pos
  have key : ∀ m, 0 < m → ∀ e : ℕ, ‖PowerSeries.coeff m (φ₀ y)‖ ≤ c' ^ p ^ e * ‖(y : P)‖ := by
    intro m hm e
    obtain ⟨z, hz, hzy⟩ := exists_pow_pow_eq_of_exists_pow_eq hP₀ e y hy
    let zC : CC := ⟨z, hKC (hle hz)⟩
    have hyz : y = zC ^ p ^ e := Subtype.ext (by simp [zC, hzy])
    refine (norm_coeff_le_norm_pointOfLift_sub hφ hCN hu y m hm).trans ?_
    rw [hyz, pointOfLift_pow_sub hφ hCN hKC hu, norm_pow]
    have h1 := norm_pointOfLift_sub_le hφ hu.1.le hc zC (hle hz)
    calc ‖pointOfLift hφ u hu.1.le zC - zC‖ ^ p ^ e ≤ (c' * ‖(zC : P)‖) ^ p ^ e :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = c' ^ p ^ e * ‖((zC ^ p ^ e : CC) : P)‖ := by push_cast; rw [mul_pow, norm_pow]
  have ht : Tendsto (fun e : ℕ => c' ^ p ^ e * ‖(y : P)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun e : ℕ => p ^ e) atTop atTop :=
      tendsto_atTop_mono (fun e => (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) tendsto_id
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hc'0 hc'1).comp h1
    simpa using h2.mul_const ‖(y : P)‖
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using (hφ.1 y).2
  · rw [PowerSeries.coeff_C, if_neg hm.ne']
    exact norm_le_zero_iff.1 (ge_of_tendsto' ht (key m hm))

lemma norm_coeff_lt_of_norm_pow_sub_lt {y : CC} (hy : (y : P) ≠ 0) (e : ℕ) (c : P) (hc : c ∈ K')
    (h : ‖(y : P) ^ p ^ e - c‖ < ‖(y : P)‖ ^ p ^ e) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ y)‖ < ‖(y : P)‖ := by
  obtain ⟨c₀, hc1, hc₀⟩ := hφ.2.2
  refine lt_of_le_of_lt (norm_coeff_le_norm_pointOfLift_sub hφ hCN hu y m hm) ?_
  set Y : CC := y ^ p ^ e
  let cC : CC := ⟨c, hKC hc⟩
  have hY : (Y : P) = (y : P) ^ p ^ e := by simp [Y]
  have hY0 : (Y : P) ≠ 0 := by rw [hY]; exact pow_ne_zero _ hy
  have hYpos : 0 < ‖(Y : P)‖ := norm_pos_iff.2 hY0
  have hd : ‖((Y - cC : CC) : P)‖ < ‖(Y : P)‖ := by
    simpa [hY, cC, norm_pow] using h
  have hcY : ‖(cC : P)‖ ≤ ‖(Y : P)‖ := by
    have : (cC : P) = Y - ((Y - cC : CC) : P) := by simp
    rw [this]; exact norm_sub_le_of_norm_le le_rfl hd.le
  have e1 : pointOfLift hφ u hu.1.le Y - Y = (pointOfLift hφ u hu.1.le (Y - cC) - ((Y - cC : CC) : P)) +
      (pointOfLift hφ u hu.1.le cC - cC) := by
    rw [map_sub]; push_cast; ring
  have e2 : ‖pointOfLift hφ u hu.1.le Y - Y‖ < ‖(Y : P)‖ := by
    rw [e1]
    refine norm_add_lt_of_lt (lt_of_le_of_lt (norm_sub_le_of_norm_le (norm_pointOfLift_le hφ hu.1.le _) le_rfl) hd) ?_
    refine lt_of_le_of_lt (norm_pointOfLift_sub_le hφ hu.1.le hc₀ cC hc) ?_
    calc max c₀ 0 * ‖(cC : P)‖ ≤ max c₀ 0 * ‖(Y : P)‖ :=
          mul_le_mul_of_nonneg_left hcY (le_max_right _ _)
      _ < 1 * ‖(Y : P)‖ := mul_lt_mul_of_pos_right (max_lt hc1 one_pos) hYpos
      _ = _ := one_mul _
  rw [pointOfLift_pow_sub hφ hCN hKC hu, norm_pow, hY, norm_pow] at e2
  exact lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) e2

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
