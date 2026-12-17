import Desingularization.LogResolution.AbhyankarInequality.SupAdjoinApproximation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem pow_mem_primeToPRootsOfTerms (hx : Desingularization.MultiplicativelyIndependentValues w x) {t : Ω} (ht : t ∈ primeToPRootsOfTerms κ₀ p x) (n : ℕ) : t ^ n ∈ primeToPRootsOfTerms κ₀ p x := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_primeToPRootsOfTerms
  | succ n ih => rw [pow_succ]; exact mul_mem_primeToPRootsOfTerms hpf.out hx.1 ih ht

theorem isIntegral_of_mem_primeToPRootsOfTerms {F : IntermediateField k Ω} (hκF : κ₀ ≤ F) (hxF : ∀ i, x i ∈ F) {t : Ω}
    (ht : t ∈ primeToPRootsOfTerms κ₀ p x) : IsIntegral F t := by
  obtain ⟨N, hN, c, hc, _, a, h⟩ := ht
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
  have hm : ∏ i, x i ^ a i ∈ F := prod_mem fun i _ => zpow_mem (hxF i) _
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) ?_
  rw [h]
  exact IsIntegral.mul (SeparableClosureField.isIntegral_of_le hκF (mem_separableClosureRestrictScalars_iff.1 hc).isIntegral)
    (isIntegral_algebraMap (x := (⟨_, hm⟩ : F)))

theorem exists_valuation_pow_eq_of_not_dvd [IsAlgClosed Ω] {E : IntermediateField k Ω}
    (hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a) (hRootsSubE : primeToPRootsOfTerms κ₀ p x ⊆ E) :
    ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a := by
  intro n hn a ha
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  by_cases ha0 : a = 0
  · exact ⟨0, zero_mem _, by simp [ha0, hn0]⟩
  obtain ⟨t, ht, hlt⟩ := hLeadE a ha ha0
  have hwt : w t = w a := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero hn0)
  exact ⟨s, hRootsSubE (mem_primeToPRootsOfTerms_of_pow_eq hpf.out hn ht hs), by rw [← map_pow, hs, hwt]⟩

theorem exists_valuation_sub_lt_one_of_valuation_le_one (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) {E : IntermediateField k Ω}
    (hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a) {b : Ω} (hb : b ∈ E)
    (hb1 : w b ≤ 1) : ∃ c ∈ separableClosureRestrictScalars κ₀, w (b - c) < 1 := by
  rcases lt_or_eq_of_le hb1 with h | h
  · exact ⟨0, zero_mem _, by rwa [sub_zero]⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  obtain ⟨t, ht, hlt⟩ := hLeadE b hb hb0
  have hwt : w t = w b := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  exact ⟨t, mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx ht (hwt.trans h), h ▸ hlt⟩

theorem exists_near_separableClosureRestrictScalars_of_simple_root [IsAlgClosed Ω] : ∀ G : Polynomial Ω, G.Monic →
    (∀ i, G.coeff i ∈ separableClosureRestrictScalars κ₀ ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
    w ((derivative G).eval θ) = 1 → ∃ c ∈ separableClosureRestrictScalars κ₀, w (θ - c) < 1 := by
  intro G hm hG θ hθ hD
  refine ⟨θ, mem_separableClosureRestrictScalars_of_simple_root G hm (fun i => (hG i).1) hθ ?_, by simp⟩
  intro h0; simp [h0] at hD

end Desingularization.LogResolution.Henselization.PrimeToPRoots
