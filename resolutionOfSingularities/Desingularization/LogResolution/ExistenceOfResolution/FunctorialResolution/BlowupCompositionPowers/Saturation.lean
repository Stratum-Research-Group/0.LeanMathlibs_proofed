import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesFiltration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.Saturation
universe u

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.pow_mul_le_shift (I : Ideal A) (K : ℕ → Ideal A) (hK : ∀ d, I * K d ≤ K (d + 1)) :
    ∀ i d, I ^ i * K d ≤ K (d + i) := by
  intro i
  induction i with
  | zero => intro d; simp
  | succ i ih =>
    intro d
    rw [pow_succ', mul_assoc]
    exact (Ideal.mul_mono_right (ih d)).trans (hK _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_eq_mul_of_saturation (I : Ideal A) (G : Finset A) (hG : Ideal.span (G : Set A) = I) {c : A}
    (hc : c ∈ nonZeroDivisors A) (hcI : c ∈ I) (K : ℕ → Ideal A) (hK : ∀ d, I * K d ≤ K (d + 1))
    (hKS : ∀ d, ∀ r ∈ K d, ∃ N, ∀ b ∈ G, b ^ N * r ∈ I ^ (N + d)) :
    ∃ d₀, ∀ d ≥ d₀, K (d + 1) = I * K d := by
  obtain ⟨m₀, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_mem_pow_of_mul_pow_mem I hc hcI
  have hKI : ∀ d ≥ m₀, K d ≤ I ^ d := by
    intro d hd r hr
    obtain ⟨N, hN⟩ := hKS d r hr
    obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_mem_of_generators I G hG N d r hN
    exact hm d hd M r hM
  let E : ℕ → Ideal A := fun j => K (j + m₀) ⊓ I ^ j
  have hmul : ∀ i j, I ^ i * E j ≤ E (i + j) := by
    intro i j
    refine le_inf ?_ ?_
    · refine (Ideal.mul_mono_right inf_le_left).trans ?_
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.pow_mul_le_shift I K hK i (j + m₀)
      rwa [show j + m₀ + i = i + j + m₀ by omega] at this
    · refine (Ideal.mul_mono_right inf_le_right).trans ?_
      rw [pow_add]
  obtain ⟨D, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_filtration_stable I E (fun j => inf_le_right) hmul
  refine ⟨D + m₀, fun d hd => le_antisymm ?_ (hK d)⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = j + m₀ := ⟨d - m₀, by omega⟩
  intro r hr
  have hrE : r ∈ E (j + 1) := by
    refine ⟨by rwa [show j + 1 + m₀ = j + m₀ + 1 by omega], ?_⟩
    exact Ideal.pow_le_pow_right (by omega) (hKI (j + m₀ + 1) (by omega) hr)
  exact Ideal.mul_mono_right inf_le_left (hD j (by omega) hrE)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.Saturation
