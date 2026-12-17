import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PowerSeriesNormOne
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem norm_coeff_le_of_norm_tsum_mul_pow_le [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (z : Ω) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (a : ℕ → Ω) (K : ℝ) (ha : ∀ e, ‖a e‖ ≤ K * ‖z‖ ^ e) (D : ℝ) (hD : 0 ≤ D)
    (hF : ∀ c : Ω, ‖c‖ < 1 → ‖∑' e, a e * c ^ e‖ ≤ D) (e₀ : ℕ) : ‖a e₀‖ ≤ D := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hV0 : 0 < ‖a e₀‖ := lt_of_le_of_lt hD hlt
  set q := D / ‖a e₀‖ with hq
  have hq0 : 0 ≤ q := div_nonneg hD hV0.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hV0]; exact hlt
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (pow_pos hzpos e₀) hq1
  set m := m₀ + 1
  have hm : q ^ m < ‖z‖ ^ e₀ := lt_of_le_of_lt (pow_le_pow_of_le_one hq0 hq1.le (by omega)) hm₀
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.succ_pos m₀)
  set ρ := ‖t‖ with hρ
  have hρm : ρ ^ m = ‖z‖ := by rw [hρ, ← norm_pow, ht]
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := by
    by_contra h; rw [not_lt] at h
    have := one_le_pow₀ (n := m) h
    rw [hρm] at this; linarith
  have hρe : q < ρ ^ e₀ := by
    by_contra h; rw [not_lt] at h
    have h1 : (ρ ^ e₀) ^ m ≤ q ^ m := pow_le_pow_left₀ (pow_nonneg hρ0 _) h m
    rw [← pow_mul, mul_comm, pow_mul, hρm] at h1
    linarith
  set V := ‖a e₀‖ * ρ ^ e₀ with hV
  have hVD : D < V := by
    rw [hV]; rw [hq, div_lt_iff₀ hV0] at hρe; linarith
  set K' := |K| + 1
  have hK' : 0 < K' := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (lt_of_le_of_lt hD hVD) hK') hz1
  have hbig : ∀ e, n ≤ e → ‖a e‖ ≤ K' * ‖z‖ ^ n := by
    intro e he
    calc ‖a e‖ ≤ K * ‖z‖ ^ e := ha e
      _ ≤ |K| * ‖z‖ ^ e := mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg (norm_nonneg _) _)
      _ ≤ K' * ‖z‖ ^ n := mul_le_mul (by linarith) (pow_le_pow_of_le_one (norm_nonneg _) hz1.le he)
          (pow_nonneg (norm_nonneg _) _) (by linarith)
  have hKV : K' * ‖z‖ ^ n < V := by
    rw [lt_div_iff₀ hK'] at hn; linarith
  let g : ℕ → ℝ := fun e => ‖a e‖ * ρ ^ e
  set N := max n e₀
  obtain ⟨es, hes, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) g ⟨e₀, by simp [N]⟩
  set M := g es with hM
  have hVM : V ≤ M := hmax e₀ (by simp [N])
  have hMpos : 0 < M := lt_of_le_of_lt hD (lt_of_lt_of_le hVD hVM)
  have hg_le : ∀ e, g e ≤ M := by
    intro e
    by_cases he : e < N + 1
    · exact hmax e (Finset.mem_range.2 he)
    · have : g e ≤ K' * ‖z‖ ^ n := by
        calc g e ≤ ‖a e‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
          _ ≤ K' * ‖z‖ ^ n := by rw [mul_one]; exact hbig e (by omega)
      linarith
  set A := a es * t ^ es with hA
  have hAn : ‖A‖ = M := by rw [hA, norm_mul, norm_pow]
  have hA0 : A ≠ 0 := by rw [← norm_ne_zero_iff, hAn]; exact hMpos.ne'
  let β : ℕ → Ω := fun e => a e * t ^ e / A
  have hβn : ∀ e, ‖β e‖ = g e / M := fun e => by
    simp only [β, g, norm_div, norm_mul, norm_pow, hAn, hρ]
  have hβ1 : ∀ e, ‖β e‖ ≤ 1 := fun e => by rw [hβn, div_le_one hMpos]; exact hg_le e
  set θ := K' * ‖z‖ ^ n / M
  have hθ : θ < 1 := by rw [div_lt_one hMpos]; linarith
  have hβN : ∀ e, N < e → ‖β e‖ ≤ θ := by
    intro e he
    rw [hβn]
    refine (div_le_div_iff_of_pos_right hMpos).2 ?_
    calc g e ≤ ‖a e‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
      _ ≤ K' * ‖z‖ ^ n := by rw [mul_one]; exact hbig e (by omega)
  have hβbd : ∀ e, ‖β e‖ ≤ (K' / M) * ‖z‖ ^ e := by
    intro e
    rw [hβn, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hMpos]
    calc g e ≤ ‖a e‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
      _ ≤ K * ‖z‖ ^ e := by rw [mul_one]; exact ha e
      _ ≤ K' * ‖z‖ ^ e :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg (norm_nonneg _) _)
  obtain ⟨γ, hγ, hγ1⟩ := exists_norm_tsum_mul_pow_eq_one hB β N θ hθ hβ1 hβN es
    (by simpa using Finset.mem_range.1 hes)
    (by rw [hβn, div_self hMpos.ne'])
    (fun γ hγ => summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 hβbd γ hγ.le)
  have hc : ‖t * γ‖ < 1 := by rw [norm_mul, hγ, mul_one]; exact hρ1
  have hsum : ∑' e, a e * (t * γ) ^ e = A * ∑' e, β e * γ ^ e := by
    rw [← tsum_mul_left]; congr 1; ext e; simp only [β]; field_simp; ring
  have := hF (t * γ) hc
  rw [hsum, norm_mul, hAn, hγ1, mul_one] at this
  linarith

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
