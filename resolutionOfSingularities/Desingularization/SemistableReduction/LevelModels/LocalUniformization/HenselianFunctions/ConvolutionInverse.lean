import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowTranslateOfMovedPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {R₀ : Type*} [CommRing R₀] [Algebra R₀ Ω] (R : Subalgebra R₀ Ω)

def convolution (s t : ℕ → Ω) (e : ℕ) : Ω := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p.1 * t p.2

theorem convolution_eq_sum_range (s t : ℕ → Ω) (e : ℕ) : convolution s t e = ∑ i ∈ Finset.range (e + 1), s i * t (e - i) := by
  unfold convolution
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ e |>.trans rfl

theorem convolution_mem {s t : ℕ → Ω} (hs : ∀ e, s e ∈ R) (ht : ∀ e, t e ∈ R) (e : ℕ) : convolution s t e ∈ R :=
  Subalgebra.sum_mem _ (fun _ _ => Subalgebra.mul_mem _ (hs _) (ht _))

theorem norm_convolution_lt_one {s t : ℕ → Ω} (hs : ∀ e, ‖s e‖ ≤ 1) (ht : ∀ e, ‖t e‖ ≤ 1) (hs' : ∀ e, 0 < e → ‖s e‖ < 1)
    (ht' : ∀ e, 0 < e → ‖t e‖ < 1) (e : ℕ) (he : 0 < e) : ‖convolution s t e‖ < 1 := by
  unfold convolution
  obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, e), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal e).Nonempty) (fun p => s p.1 * t p.2)
  refine lt_of_le_of_lt hle ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · have h2 : 0 < p.2 := by omega
    calc ‖s p.1‖ * ‖t p.2‖ ≤ 1 * ‖t p.2‖ := by gcongr; exact hs _
      _ < 1 := by rw [one_mul]; exact ht' _ h2
  · calc ‖s p.1‖ * ‖t p.2‖ ≤ ‖s p.1‖ * 1 := by gcongr; exact ht _
      _ < 1 := by rw [mul_one]; exact hs' _ h1

theorem inverse_mem_of_convolution_eq {s t : ℕ → Ω} (hs0 : s 0 = 1) (hs : ∀ e, s e ∈ R)
    (hst : ∀ e, convolution s t e = if e = 0 then 1 else 0) : ∀ e, t e ∈ R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h := hst e
    rw [convolution_eq_sum_range, Finset.sum_range_succ', hs0, one_mul, Nat.sub_zero] at h
    have key : t e = (if e = 0 then 1 else 0) - ∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1)) := by
      rw [← h]; ring
    rw [key]
    refine Subalgebra.sub_mem _ (by split_ifs <;> simp) ?_
    refine Subalgebra.sum_mem _ (fun i hi => Subalgebra.mul_mem _ (hs _) (ih _ ?_))
    rw [Finset.mem_range] at hi
    omega

theorem norm_inverse_le_one_and_lt_one {s t : ℕ → Ω} (hs0 : s 0 = 1) (_hs : ∀ e, ‖s e‖ ≤ 1) (hs' : ∀ e, 0 < e → ‖s e‖ < 1)
    (hst : ∀ e, convolution s t e = if e = 0 then 1 else 0) : ∀ e, ‖t e‖ ≤ 1 ∧ (0 < e → ‖t e‖ < 1) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h := hst e
    rw [convolution_eq_sum_range, Finset.sum_range_succ', hs0, one_mul, Nat.sub_zero] at h
    have key : t e = (if e = 0 then 1 else 0) - ∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1)) := by
      rw [← h]; ring
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp at key; rw [key]; simp
    have hsum : ‖∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1))‖ < 1 := by
      obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (⟨0, by simp [he]⟩ : (Finset.range e).Nonempty) (fun i => s (i + 1) * t (e - (i + 1)))
      refine lt_of_le_of_lt hle ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      calc ‖s (i + 1)‖ * ‖t (e - (i + 1))‖ ≤ ‖s (i + 1)‖ * 1 := by gcongr; exact (ih _ (by omega)).1
        _ < 1 := by rw [mul_one]; exact hs' _ (Nat.succ_pos i)
    rw [key, if_neg (by omega), zero_sub, norm_neg]
    exact ⟨hsum.le, fun _ => hsum⟩

end

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
