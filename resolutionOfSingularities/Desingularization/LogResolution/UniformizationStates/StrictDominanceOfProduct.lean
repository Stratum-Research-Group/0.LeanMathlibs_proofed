import Desingularization.LogResolution.UniformizationStates.CoeffwiseDerivative
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem exists_last_max_weightedValue {ρ : ℝ≥0} {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) (h0 : coeff 0 f ≠ 0) :
    ∃ t, (∀ m, weightedValue v ρ f m ≤ weightedValue v ρ f t) ∧ ∀ m, t < m → weightedValue v ρ f m < weightedValue v ρ f t := by
  have hF : 0 < weightedValue v ρ f 0 := by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 h0)
  obtain ⟨N, hN⟩ := hf _ hF
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨a, ha, hamax⟩ := (Finset.range (N + 1)).exists_max_image (weightedValue v ρ f) hne
  set S := (Finset.range (N + 1)).filter (fun m => weightedValue v ρ f m = weightedValue v ρ f a)
  have hS : S.Nonempty := ⟨a, by simp [S, ha]⟩
  set t := S.max' hS
  have ht : t ∈ S := S.max'_mem hS
  have htv : weightedValue v ρ f t = weightedValue v ρ f a := (Finset.mem_filter.1 ht).2
  have hall : ∀ m, weightedValue v ρ f m ≤ weightedValue v ρ f a := by
    intro m
    by_cases hm : m < N + 1
    · exact hamax m (Finset.mem_range.2 hm)
    · exact (hN m (by omega)).le.trans (hamax 0 (by simp))
  refine ⟨t, fun m => htv ▸ hall m, fun m hm => ?_⟩
  rw [htv]
  rcases (hall m).lt_or_eq with h | h
  · exact h
  · exfalso
    by_cases hmN : m < N + 1
    · have : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hmN, h⟩
      exact absurd (S.le_max' m this) (not_le.2 hm)
    · have := hN m (by omega)
      rw [h] at this
      exact absurd (hamax 0 (by simp)) (not_le.2 this)

theorem constantCoeffStrictlyDominates_of_mul {ρ : ℝ≥0} {f g : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) (hg : WeightedCoeffTendsToZero v ρ g)
    (hfg : ConstantCoeffStrictlyDominates v ρ (f * g)) : ConstantCoeffStrictlyDominates v ρ f := by
  have h00 : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by simp [coeff_mul]
  have hf0 : coeff 0 f ≠ 0 := fun h => hfg.1 (by rw [h00, h, zero_mul])
  have hg0 : coeff 0 g ≠ 0 := fun h => hfg.1 (by rw [h00, h, mul_zero])
  obtain ⟨tf, hf1, hf2⟩ := exists_last_max_weightedValue hf hf0
  obtain ⟨tg, hg1, hg2⟩ := exists_last_max_weightedValue hg hg0
  suffices htf : tf = 0 by
    subst htf; exact ⟨hf0, fun m hm => hf2 m hm⟩
  by_contra htf
  have hFp : 0 < weightedValue v ρ f tf :=
    lt_of_lt_of_le (by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hf0)) (hf1 0)
  have hGp : 0 < weightedValue v ρ g tg :=
    lt_of_lt_of_le (by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg0)) (hg1 0)
  have hρ : ρ ≠ 0 := by
    intro h0
    have := hFp; simp [weightedValue, h0, zero_pow htf] at this
  have hmem : (tf, tg) ∈ Finset.HasAntidiagonal.antidiagonal (tf + tg) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have htop : weightedValue v ρ (f * g) (tf + tg) = weightedValue v ρ f tf * weightedValue v ρ g tg := by
    rw [weightedValue, coeff_mul]
    have hρm : 0 < ρ ^ (tf + tg) := pow_pos (pos_iff_ne_zero.2 hρ) _
    rw [v.map_sum_eq_of_lt hmem (fun p hp => ?_)]
    · exact valuation_coeff_mul_coeff_mul_pow ρ f g hmem
    · obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
      have hpne : p ≠ (tf, tg) := by simpa using hp2
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp1
      rw [← mul_lt_mul_iff_left₀ hρm, valuation_coeff_mul_coeff_mul_pow ρ f g hp1, valuation_coeff_mul_coeff_mul_pow ρ f g hmem]
      rcases lt_trichotomy p.1 tf with h | h | h
      · have h2 : tg < p.2 := by omega
        calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ weightedValue v ρ f tf * weightedValue v ρ g p.2 :=
              mul_le_mul_of_nonneg_right (hf1 _) zero_le
          _ < weightedValue v ρ f tf * weightedValue v ρ g tg := mul_lt_mul_of_pos_left (hg2 _ h2) hFp
      · exfalso; apply hpne; ext <;> simp <;> omega
      · calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ weightedValue v ρ f p.1 * weightedValue v ρ g tg :=
              mul_le_mul_of_nonneg_left (hg1 _) zero_le
          _ < weightedValue v ρ f tf * weightedValue v ρ g tg := mul_lt_mul_of_pos_right (hf2 _ h) hGp
  have hlt := hfg.2 (tf + tg) (by omega)
  rw [htop, weightedValue_zero_eq, h00, map_mul, ← weightedValue_zero_eq ρ f, ← weightedValue_zero_eq ρ g] at hlt
  exact absurd (mul_le_mul (hf1 0) (hg1 0) zero_le zero_le) (not_le.2 hlt)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
