import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DivisibilityWitness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.LucasDivisibility

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma block_succ {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : IsAlmostIterativeSubalgebra v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) {u : K} {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, T v ρ (θ u - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    {B δ : ℝ≥0} (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ)
    {h : K} (hh : h ∈ A) (hB : ∀ n, t v θ ρ h n ≤ B) (M : ℕ)
    (htop : ∀ n, q * (M + 1) ≤ n → t v θ ρ h n ≤ δ) :
    (∀ n, q * M ≤ n → t v θ ρ (h - coeffMap θ (q * M) h * u ^ M) n ≤ δ) ∧
      (∀ n, n < q * M → t v θ ρ (coeffMap θ (q * M) h * u ^ M) n ≤ ϑ * B) := by
  have hρ := hS.pos
  have hρM : 0 < ρ ^ (q * M) := pow_pos hρ _
  have hFb : ∀ n, T v ρ (θ u ^ M - PowerSeries.X ^ (q * M)) n ≤ ϑ * ρ ^ (q * M) :=
    gaussNorm_pow_sub hρ hϑ (by ring) hE M
  have hgn : generator v θ ρ h ≤ B := term_le hB
  have hcB : c * generator v θ ρ h ≤ c * B := mul_le_mul_of_nonneg_left hgn (by positivity)
  have hPb' : ∀ r, T v ρ (θ (coeffMap θ (q * M) h)) r * ρ ^ (q * M) ≤
      max (t v θ ρ h (r + q * M)) (c * B) := fun r =>
    (shift_eq hS hh (q * M) r).trans (max_le_max le_rfl hcB)
  have hPb : ∀ r, T v ρ (θ (coeffMap θ (q * M) h)) r ≤ B / ρ ^ (q * M) := fun r => by
    rw [le_div_iff₀ hρM]
    refine (hPb' r).trans (max_le (hB _) ?_)
    calc c * B ≤ 1 * B := mul_le_mul_of_nonneg_right hS.lt.le (by positivity)
      _ = B := one_mul B
  have hPF : ∀ n, T v ρ (θ (coeffMap θ (q * M) h) * (θ u ^ M - PowerSeries.X ^ (q * M))) n ≤ ϑ * B :=
    fun n => by
      refine (gaussNorm_mul_le hρ hPb hFb n).trans (le_of_eq ?_)
      field_simp
  have hD : θ (coeffMap θ (q * M) h * u ^ M) = PowerSeries.X ^ (q * M) * θ (coeffMap θ (q * M) h) +
      θ (coeffMap θ (q * M) h) * (θ u ^ M - PowerSeries.X ^ (q * M)) := by
    rw [map_mul, map_pow]; ring
  have hXP : ∀ n, T v ρ (PowerSeries.X ^ (q * M) * θ (coeffMap θ (q * M) h)) n =
      if q * M ≤ n then T v ρ (θ (coeffMap θ (q * M) h)) (n - q * M) * ρ ^ (q * M) else 0 := by
    intro n; unfold T; rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hn
    · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    · simp
  constructor
  · intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + q * M := ⟨n - q * M, by omega⟩
    have hsplit : θ (h - coeffMap θ (q * M) h * u ^ M) =
        (θ h - PowerSeries.X ^ (q * M) * θ (coeffMap θ (q * M) h)) -
          θ (coeffMap θ (q * M) h) * (θ u ^ M - PowerSeries.X ^ (q * M)) := by
      rw [map_sub, hD]; ring
    show T v ρ (θ (h - coeffMap θ (q * M) h * u ^ M)) (r + q * M) ≤ δ
    rw [hsplit]
    refine (gaussNorm_sub_le _ _ _).trans (max_le ?_ ((hPF _).trans hϑδ))
    by_cases hr : r < q
    · have hC : (((r + q * M).choose (q * M) : ℕ) : K) = 1 := by
        rw [← Nat.cast_one, CharP.natCast_eq_natCast K p]
        have hr' : r < p ^ a := by rw [← hqa]; exact hr
        have := lucas_dvd (p := p) a M r hr'
        rw [hqa, add_comm]; exact this
      have he := hS.characterDegree h hh (q * M) r
      rw [hC, one_mul] at he
      unfold T
      rw [map_sub, PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
        ← neg_sub, Valuation.map_neg]
      exact (he.trans hcB).trans hcδ
    · have hle : q * (M + 1) ≤ r + q * M := by rw [mul_add, mul_one]; omega
      refine (gaussNorm_sub_le _ _ _).trans (max_le (htop _ hle) ?_)
      rw [hXP, if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact (hPb' r).trans (max_le (htop _ hle) hcδ)
  · intro n hn
    show T v ρ (θ (coeffMap θ (q * M) h * u ^ M)) n ≤ ϑ * B
    rw [hD]
    refine (gaussNorm_add_le _ _ _).trans (max_le ?_ (hPF n))
    rw [hXP, if_neg (by omega)]; positivity

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.LucasDivisibility
