import Desingularization.SemistableReduction.DerivationLifting.UniversalArtinSchreierTranslation
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem taylorExpansionAt_zero (f : PowerSeries P) : taylorExpansionAt 0 f = f := by
  apply powerSeriesEquivMvPowerSeriesFinOne.injective
  rw [powerSeriesEquivMvPowerSeriesFinOne_taylorExpansionAt]
  convert Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (powerSeriesEquivMvPowerSeriesFinOne f) using 2
  funext m; fin_cases m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

theorem rescale_C (t a : P) : PowerSeries.rescale t (PowerSeries.C a) = PowerSeries.C a := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem exists_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) : ∃ C, ∀ m, f m ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨1 + ∑ k ∈ Finset.range N, |f k|, fun m => ?_⟩
  have h0 : 0 ≤ ∑ k ∈ Finset.range N, |f k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rcases lt_or_ge m N with h | h
  · have := Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 h)
    have := le_abs_self (f m)
    linarith
  · have := hN m h; linarith

theorem coeffsNormLeOne_of_artinSchreier_of_tendsto (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {π : P} (hπ1 : ‖π‖ < 1) {H y : PowerSeries P}
    (hH : CoeffsNormLeOne H) (hy : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H)
    (hconv : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) atTop (𝓝 0)) :
    CoeffsNormLeOne y := by
  rw [coeffsNormLeOne_powerSeries_iff]
  intro n
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := n) fun r hr0 hr1 => ?_
  obtain ⟨t, ht⟩ := honto r hr0.le
  obtain ⟨C, hC⟩ := exists_le_of_tendsto_zero (hconv r hr0 hr1)
  set Y := PowerSeries.rescale t y
  have hYb : ∃ C : ℝ, ∀ I, ‖MvPowerSeries.coeff I Y‖ ≤ C := ⟨C, fun I => by
    rw [finsupp_unit_eq_single I]
    show ‖PowerSeries.coeff (I ()) Y‖ ≤ C
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, ht, mul_comm]; exact hC _⟩
  have hYeq : Y ^ p - PowerSeries.C (π ^ (p - 1)) * Y = PowerSeries.rescale t H := by
    rw [← hy, map_sub, map_mul, rescale_C, map_pow (PowerSeries.rescale t)]
  have hYI : CoeffsNormLeOne Y := by
    refine coeffsNormLeOne_of_artinSchreier_of_bounded p hYb (c := π ^ (p - 1)) ?_ ?_
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hπ1 (by have := hp.out.two_le; omega)
    · have : Y ^ p - MvPowerSeries.C (π ^ (p - 1)) * Y = PowerSeries.rescale t H := hYeq
      rw [this, coeffsNormLeOne_powerSeries_iff]
      intro m
      rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, ht]
      calc r ^ m * ‖PowerSeries.coeff m H‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hr0.le hr1.le) ((coeffsNormLeOne_powerSeries_iff H).1 hH m) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
  have := (coeffsNormLeOne_powerSeries_iff Y).1 hYI n
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, ht, mul_comm] at this
  exact this

theorem artinSchreier_add_C_sub_constantCoeff {π y₀ : P} {H y : PowerSeries P} (hy : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H)
    (hy₀ : y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H) :
    (y + PowerSeries.C (y₀ - PowerSeries.constantCoeff y)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * (y + PowerSeries.C (y₀ - PowerSeries.constantCoeff y)) = H ∧
    PowerSeries.constantCoeff (y + PowerSeries.C (y₀ - PowerSeries.constantCoeff y)) = y₀ := by
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  refine ⟨?_, by simp⟩
  have h0 := congrArg PowerSeries.constantCoeff hy
  simp only [map_sub, map_pow, map_mul, PowerSeries.constantCoeff_C] at h0
  have hd : (y₀ - PowerSeries.constantCoeff y) ^ p - π ^ (p - 1) * (y₀ - PowerSeries.constantCoeff y) = 0 := by
    rw [sub_pow_char]; linear_combination hy₀ - h0
  rw [add_pow_char, ← map_pow]
  have : PowerSeries.C ((y₀ - PowerSeries.constantCoeff y) ^ p) =
      PowerSeries.C (π ^ (p - 1)) * PowerSeries.C (y₀ - PowerSeries.constantCoeff y) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hd, map_zero]
  rw [this]; linear_combination hy

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
