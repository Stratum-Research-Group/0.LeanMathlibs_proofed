import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ArtinSchreierTypeFour
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (w : Valuation Ω ℝ≥0)

theorem isConstant_of (p : ℕ) [Fact p.Prime] (C : IntermediateField k Ω) (T : Ω) (ρ : ℝ≥0)
    (h42 : ∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ C) → ∃ s : ℝ≥0, ρ < s ∧
      ∀ c ∈ C, w (T - c) < s → w (G.eval c - G.eval T) < w (G.eval T))
    (N J : ℕ) (b : ℕ → C → C) (B : ℕ → Polynomial C) (hbB : ∀ i c, b i c ^ p ^ J = (B i).eval c)
    (hvan : ∀ i c, (p ∣ i ∨ N < i) → b i c = 0) :
    ∃ s₀, ρ < s₀ ∧ ∀ i (c c' : C), w (T - c) < s₀ → w (T - c') < s₀ → w (b i c : Ω) = w (b i c') := by
  have hp := (Fact.out : p.Prime)
  have hpJ : p ^ J ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hone : ∀ i, ∃ s, ρ < s ∧ ∀ c c' : C, w (T - c) < s → w (T - c') < s →
      w (b i c : Ω) = w (b i c') := by
    intro i
    by_cases hB : B i = 0
    · have h0 : ∀ c, b i c = 0 := fun c => by
        have := hbB i c
        rw [hB, eval_zero] at this
        exact (pow_eq_zero_iff hpJ).1 this
      exact ⟨ρ + 1, lt_add_one ρ, fun c c' _ _ => by rw [h0, h0]⟩
    · obtain ⟨s, hs, h⟩ := h42 ((B i).map (algebraMap C Ω))
        ((Polynomial.map_ne_zero_iff (algebraMap C Ω).injective).2 hB)
        (fun j => by rw [coeff_map]; exact ((B i).coeff j).2)
      refine ⟨s, hs, fun c c' hc hc' => ?_⟩
      have hv : ∀ c : C, w (T - c) < s →
          w (b i c : Ω) ^ (p ^ J) = w (((B i).map (algebraMap C Ω)).eval T) := by
        intro c hc
        have e1 : ((B i).map (algebraMap C Ω)).eval (c : Ω) = (b i c : Ω) ^ (p ^ J) := by
          rw [eval_map, show (c : Ω) = algebraMap C Ω c from rfl, eval₂_at_apply, ← hbB]
          rfl
        have h1 := h c c.2 hc
        have e2 : ((B i).map (algebraMap C Ω)).eval (c : Ω) = ((B i).map (algebraMap C Ω)).eval T +
            (((B i).map (algebraMap C Ω)).eval (c : Ω) - ((B i).map (algebraMap C Ω)).eval T) := by ring
        rw [← map_pow, ← e1, e2, Valuation.map_add_eq_of_lt_left _ h1]
      exact (pow_left_inj₀ zero_le zero_le hpJ).1 ((hv c hc).trans (hv c' hc').symm)
  choose sf hsf using hone
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨(Finset.range (N + 1)).inf' hne sf, (Finset.lt_inf'_iff hne).2 fun i _ => (hsf i).1,
    fun i c c' hc hc' => ?_⟩
  by_cases hi : i ≤ N
  · have hle : (Finset.range (N + 1)).inf' hne sf ≤ sf i :=
      Finset.inf'_le sf (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact (hsf i).2 c c' (hc.trans_le hle) (hc'.trans_le hle)
  · rw [hvan i c (Or.inr (by omega)), hvan i c' (Or.inr (by omega))]

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierReduction
