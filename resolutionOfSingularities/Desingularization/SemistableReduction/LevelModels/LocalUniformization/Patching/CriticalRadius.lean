import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.ChartRingGaussNorm
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.GaussNormCharts
namespace CriticalRadiusBounds

variable {c : ℕ → ℝ}

theorem bddAbove_range_coeff_mul_pow (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    BddAbove (Set.range fun n => c n * r ^ n) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact mul_le_one₀ (hc n).2 (pow_nonneg h0 n) (pow_le_one₀ h0 h1)⟩

theorem coeff_mul_pow_le_gaussNorm (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    c n * r ^ n ≤ gaussNorm c r := le_ciSup (bddAbove_range_coeff_mul_pow hc h0 h1) n

theorem gaussNorm_le_iff (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (A : ℝ) :
    gaussNorm c r ≤ A ↔ ∀ n, c n * r ^ n ≤ A := ciSup_le_iff (bddAbove_range_coeff_mul_pow hc h0 h1)

theorem rpow_one_div_pow {a : ℝ} {m : ℕ} (hm : m ≠ 0) (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / m)) ^ m = a := by
  rw [one_div, Real.rpow_inv_natCast_pow ha hm]

theorem rpow_one_div_le_iff_le_pow {a r : ℝ} {m : ℕ} (hm : m ≠ 0) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    a ^ ((1 : ℝ) / m) ≤ r ↔ a ≤ r ^ m := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg ha _) hr hm, rpow_one_div_pow hm ha]

end CriticalRadiusBounds

open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.GaussNormCharts.CriticalRadiusBounds

theorem criticalRadiusProperties : CriticalRadiusProperties := by
  intro c ν hν hc hc0 hc1 Γ
  set f : ℕ → ℝ := fun n => c n ^ ((1 : ℝ) / ((ν - n : ℕ) : ℝ)) with hf
  have hS : {t | ∃ n < ν, t = c n ^ ((1 : ℝ) / ((ν - n : ℕ) : ℝ))} = f '' Set.Iio ν := by
    ext t; constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  have hΓ : Γ = sSup (f '' Set.Iio ν) := by rw [← hS]
  have hfin : (f '' Set.Iio ν).Finite := (Set.finite_Iio ν).image f
  have hne : (f '' Set.Iio ν).Nonempty := ⟨f 0, 0, by simp; omega, rfl⟩
  have hbdd : BddAbove (f '' Set.Iio ν) := hfin.bddAbove
  have hle : ∀ n < ν, f n ≤ Γ := fun n hn => hΓ ▸ le_csSup hbdd ⟨n, hn, rfl⟩
  have hmem : ∃ n < ν, f n = Γ := by
    obtain ⟨n, hn, e⟩ := hΓ ▸ hne.csSup_mem hfin
    exact ⟨n, hn, e⟩
  have hΓle : ∀ r, Γ ≤ r ↔ ∀ n < ν, f n ≤ r := fun r => by
    rw [hΓ, csSup_le_iff hbdd hne]
    exact ⟨fun h n hn => h _ ⟨n, hn, rfl⟩, by rintro h _ ⟨n, hn, rfl⟩; exact h n hn⟩
  have hm0 : ∀ n < ν, ν - n ≠ 0 := fun n hn => by omega
  have hfle : ∀ n < ν, ∀ r, 0 ≤ r → (f n ≤ r ↔ c n ≤ r ^ (ν - n)) := fun n hn r hr =>
    rpow_one_div_le_iff_le_pow (hm0 n hn) (hc n).1 hr
  have hpos : 0 < Γ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) (hle 0 hν)
  have hle1 : Γ ≤ 1 := (hΓle 1).2 fun n _ => Real.rpow_le_one (hc n).1 (hc n).2 (by positivity)
  have hGaussNormLeIff : ∀ r, 0 < r → r ≤ 1 → (gaussNorm c r ≤ r ^ ν ↔ Γ ≤ r) := by
    intro r h0 h1
    rw [gaussNorm_le_iff hc h0.le h1, hΓle]
    have key : ∀ n < ν, (c n * r ^ n ≤ r ^ ν ↔ f n ≤ r) := fun n hn => by
      rw [hfle n hn r h0.le, show r ^ ν = r ^ (ν - n) * r ^ n by rw [← pow_add]; congr 1; omega]
      exact mul_le_mul_iff_left₀ (pow_pos h0 n)
    refine ⟨fun h n hn => (key n hn).1 (h n), fun h n => ?_⟩
    rcases lt_or_ge n ν with hn | hn
    · exact (key n hn).2 (h n hn)
    · calc c n * r ^ n ≤ r ^ n := mul_le_of_le_one_left (pow_nonneg h0.le n) (hc n).2
        _ ≤ r ^ ν := pow_le_pow_of_le_one h0.le h1 hn
  have hex : ∃ n < ν, c n * Γ ^ n = Γ ^ ν := by
    obtain ⟨n, hn, e⟩ := hmem
    refine ⟨n, hn, ?_⟩
    have : c n = Γ ^ (ν - n) := by rw [← e]; exact (rpow_one_div_pow (hm0 n hn) (hc n).1).symm
    rw [this, ← pow_add]; congr 1; omega
  refine ⟨hpos, hle1, le_antisymm ((hGaussNormLeIff Γ hpos hle1).2 le_rfl) ?_, hex, fun hlt => ?_,
    fun r h0 h1 => hGaussNormLeIff r h0 h1⟩
  · obtain ⟨n, -, e⟩ := hex
    exact e ▸ coeff_mul_pow_le_gaussNorm hc hpos.le hle1 n
  · obtain ⟨m, hm, hcm⟩ := hc1
    rcases hm.lt_or_eq with hm | rfl
    · exfalso
      have := hle m hm
      simp only [hf, hcm, Real.one_rpow] at this
      linarith
    · exact hcm

end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.GaussNormCharts
