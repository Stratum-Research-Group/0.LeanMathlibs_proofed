import LargeCharacteristic.WeightedCentre

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal

variable {σ k : Type*} [Fintype σ] [Field k]

namespace WeightedInitialForm

def weightInf (w : σ → ℝ) (F : MvPowerSeries σ k) : ℝ≥0∞ :=
  ⨅ (b : σ →₀ ℕ) (_ : coeff b F ≠ 0), ENNReal.ofReal (exponentWeight w b)

theorem exponentWeight_nonneg {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (b : σ →₀ ℕ) :
    0 ≤ exponentWeight w b :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw s)

theorem exists_min {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) {F : MvPowerSeries σ k} (hF : F ≠ 0) :
    ∃ b₀, coeff b₀ F ≠ 0 ∧ ∀ b, coeff b F ≠ 0 → exponentWeight w b₀ ≤ exponentWeight w b := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b, coeff b F ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (ext h)
  set c := exponentWeight w b₁ with hc
  let T : Finset ℝ := (Fintype.piFinset fun s => Finset.range (⌊c / w s⌋₊ + 1)).image
      (fun b' : σ → ℕ => ∑ s, (b' s : ℝ) * w s)
  let S : Finset ℝ := T.filter (fun v => ∃ b, coeff b F ≠ 0 ∧ exponentWeight w b = v)
  have key : ∀ b, exponentWeight w b ≤ c → exponentWeight w b ∈ T := by
    intro b hb
    refine Finset.mem_image.2 ⟨fun s => if 0 < w s then b s else 0, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun s => ?_
      rw [Finset.mem_range, Nat.lt_add_one_iff]
      split_ifs with hs
      · apply Nat.le_floor
        rw [le_div_iff₀ hs]
        refine le_trans ?_ hb
        exact Finset.single_le_sum (f := fun t => (b t : ℝ) * w t)
          (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t)) (Finset.mem_univ s)
      · exact Nat.zero_le _
    · unfold exponentWeight
      refine Finset.sum_congr rfl fun s _ => ?_
      beta_reduce
      split_ifs with hs
      · rfl
      · have : w s = 0 := le_antisymm (not_lt.1 hs) (hw s)
        simp [this]
  have hS : S.Nonempty := ⟨c, Finset.mem_filter.2 ⟨key b₁ le_rfl, b₁, hb₁, rfl⟩⟩
  obtain ⟨-, b₀, hb₀, hv⟩ := Finset.mem_filter.1 (S.min'_mem hS)
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  rw [hv]
  rcases le_total (exponentWeight w b) c with h | h
  · exact S.min'_le _ (Finset.mem_filter.2 ⟨key b h, b, hb, rfl⟩)
  · exact (S.min'_le _ (Finset.mem_filter.2 ⟨key b₁ le_rfl, b₁, hb₁, rfl⟩)).trans h

theorem weightInf_eq {w : σ → ℝ} {F : MvPowerSeries σ k} {b₀ : σ →₀ ℕ}
    (hb₀ : coeff b₀ F ≠ 0)
    (hmin : ∀ b, coeff b F ≠ 0 → exponentWeight w b₀ ≤ exponentWeight w b) :
    weightInf w F = ENNReal.ofReal (exponentWeight w b₀) :=
  le_antisymm (iInf₂_le b₀ hb₀) (le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (hmin b hb))

theorem weightInf_mul {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (F G : MvPowerSeries σ k) :
    weightInf w (F * G) = weightInf w F + weightInf w G := by
  classical
  rcases eq_or_ne F 0 with rfl | hF
  · simp [weightInf]
  rcases eq_or_ne G 0 with rfl | hG
  · simp [weightInf]
  obtain ⟨b₀, hb₀, hmin₀⟩ := exists_min hw hF
  obtain ⟨b₁, hb₁, hmin₁⟩ := exists_min hw hG
  rw [weightInf_eq hb₀ hmin₀, weightInf_eq hb₁ hmin₁,
    ← ENNReal.ofReal_add (exponentWeight_nonneg hw _) (exponentWeight_nonneg hw _)]
  refine le_antisymm ?_ ?_
  · set a₀ := exponentWeight w b₀ with ha₀
    set a₁ := exponentWeight w b₁ with ha₁
    let F₀ : MvPowerSeries σ k := fun b => if exponentWeight w b = a₀ then coeff b F else 0
    let G₀ : MvPowerSeries σ k := fun b => if exponentWeight w b = a₁ then coeff b G else 0
    have hF₀ : ∀ b, coeff b F₀ = if exponentWeight w b = a₀ then coeff b F else 0 :=
      fun b => rfl
    have hG₀ : ∀ b, coeff b G₀ = if exponentWeight w b = a₁ then coeff b G else 0 :=
      fun b => rfl
    have hF₀ne : F₀ ≠ 0 := fun h => hb₀ (by
      have := congrArg (coeff b₀) h
      rwa [hF₀, if_pos rfl, map_zero] at this)
    have hG₀ne : G₀ ≠ 0 := fun h => hb₁ (by
      have := congrArg (coeff b₁) h
      rwa [hG₀, if_pos rfl, map_zero] at this)
    obtain ⟨b, hb⟩ : ∃ b, coeff b (F₀ * G₀) ≠ 0 := by
      by_contra h
      push Not at h
      exact mul_ne_zero hF₀ne hG₀ne (ext h)
    rw [coeff_mul] at hb
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    have hp₁ : exponentWeight w p.1 = a₀ := by
      by_contra h
      apply hpne
      simp [hF₀, h]
    have hp₂ : exponentWeight w p.2 = a₁ := by
      by_contra h
      apply hpne
      simp [hG₀, h]
    have hwb : exponentWeight w b = a₀ + a₁ := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, exponentWeight_add, hp₁, hp₂]
    have hcoeff : coeff b (F * G) = coeff b (F₀ * G₀) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqsum : exponentWeight w q.1 + exponentWeight w q.2 = a₀ + a₁ := by
        rw [← exponentWeight_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq, hwb]
      by_cases h₁ : exponentWeight w q.1 = a₀
      · have h₂ : exponentWeight w q.2 = a₁ := by linarith
        rw [hF₀, hG₀, if_pos h₁, if_pos h₂]
      · rw [hF₀, if_neg h₁, zero_mul]
        by_cases hq₁ : coeff q.1 F = 0
        · rw [hq₁, zero_mul]
        · have hlt : exponentWeight w q.2 < a₁ := by
            have : a₀ < exponentWeight w q.1 := lt_of_le_of_ne (hmin₀ q.1 hq₁) (Ne.symm h₁)
            linarith
          have hq₂ : coeff q.2 G = 0 := by
            by_contra hq₂
            exact absurd (hmin₁ q.2 hq₂) (not_le.2 hlt)
          rw [hq₂, mul_zero]
    have hbF : coeff b (F * G) ≠ 0 := by
      rw [hcoeff, coeff_mul]
      exact hb
    unfold weightInf
    exact iInf₂_le_of_le b hbF (by rw [hwb])
  · unfold weightInf
    refine le_iInf₂ fun b hb => ?_
    rw [coeff_mul] at hb
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, exponentWeight_add]
    exact ENNReal.ofReal_le_ofReal (add_le_add (hmin₀ _ (left_ne_zero_of_mul hpne))
      (hmin₁ _ (right_ne_zero_of_mul hpne)))

end WeightedInitialForm

end LargeCharacteristic

end
