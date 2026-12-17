import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ColonSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesFiltration
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesMonomials
open Polynomial

universe u

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_mem_pow_of_mul_pow_mem (I : Ideal A) {c : A} (hc : c ∈ nonZeroDivisors A) (hcI : c ∈ I) :
    ∃ m₀, ∀ d ≥ m₀, ∀ M r, (∀ y ∈ I ^ M, y * r ∈ I ^ (M + d)) → r ∈ I ^ d := by
  obtain ⟨m₀, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.mem_pow_of_mul_mem_pow_succ I hc hcI
  refine ⟨m₀, fun d hd M => ?_⟩
  induction M with
  | zero => intro r h; simpa using h 1 (by simp)
  | succ M ih =>
    intro r h
    apply ih
    intro y hy
    apply hm (M + d) (by omega) (y * r)
    intro x hx
    have hx' := h (x * y) (by rw [pow_succ']; exact Ideal.mul_mem_mul hx hy)
    rw [show M + 1 + d = M + d + 1 by omega] at hx'
    rwa [← mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.monomial_one_mem_reesAlgebra (I : Ideal A) {b : A} (hb : b ∈ I) : monomial 1 b ∈ reesAlgebra I := by
  rw [mem_reesAlgebra_iff]
  intro i
  rw [Polynomial.coeff_monomial_apply]
  split_ifs with h
  · subst h; simpa using hb
  · exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_mem_of_generators (I : Ideal A) (G : Finset A) (hG : Ideal.span (G : Set A) = I) (N d : ℕ) (r : A)
    (h : ∀ b ∈ G, b ^ N * r ∈ I ^ (N + d)) : ∃ M, ∀ y ∈ I ^ M, y * r ∈ I ^ (M + d) := by
  classical
  let E : ℕ → Ideal A := fun k => I ^ k ⊓ (I ^ (k + d)).colon ({r} : Set A)
  have hmul : ∀ i j, I ^ i * E j ≤ E (i + j) := by
    intro i j
    rw [Submodule.mul_le]
    intro x hx y hy
    refine ⟨?_, ?_⟩
    · rw [pow_add]; exact Ideal.mul_mem_mul hx hy.1
    · show x * y ∈ Submodule.colon (I ^ (i + j + d)) ({r} : Set A)
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have hy2 := Submodule.mem_colon_singleton.1 hy.2
      rw [smul_eq_mul] at hy2
      have h4 := Ideal.mul_mem_mul hx hy2
      rw [← pow_add, show i + (j + d) = i + j + d by omega] at h4
      rw [mul_assoc]; exact h4
  let S := reesAlgebra I
  let 𝔦 : Ideal S := Ideal.span {s : S | ∃ b ∈ G, (s : A[X]) = monomial 1 b}
  have hbI : ∀ b ∈ G, b ∈ I := fun b hb => hG ▸ Ideal.subset_span hb
  have hrad : 𝔦 ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.reesFiltrationIdeal I E hmul).radical := by
    rw [Ideal.span_le]
    rintro s ⟨b, hb, hs⟩
    refine ⟨N, fun k => ?_⟩
    show ((s ^ N : S) : A[X]).coeff k ∈ E k
    rw [SubmonoidClass.coe_pow, hs, monomial_pow, Polynomial.coeff_monomial_apply]
    split_ifs with hk
    · subst hk
      rw [one_mul]
      refine ⟨Ideal.pow_mem_pow (hbI b hb) _, ?_⟩
      show b ^ N ∈ Submodule.colon (I ^ (N + d)) ({r} : Set A)
      rw [Submodule.mem_colon_singleton, smul_eq_mul]; exact h b hb
    · exact zero_mem _
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian 𝔦)
  have h1 : ∀ b ∈ I, ∃ s ∈ 𝔦, (s : A[X]) = monomial 1 b := by
    intro b hb
    rw [← hG] at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      exact ⟨⟨monomial 1 x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.monomial_one_mem_reesAlgebra I (hbI x hx)⟩, Ideal.subset_span ⟨x, hx, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, e⟩ := hx
      obtain ⟨t, ht, e'⟩ := hy
      exact ⟨s + t, add_mem hs ht, by simp [e, e']⟩
    | smul a x _ hx =>
      obtain ⟨s, hs, e⟩ := hx
      refine ⟨algebraMap A S a * s, Ideal.mul_mem_left _ _ hs, ?_⟩
      simp [e, smul_eq_mul, Polynomial.C_mul_monomial]
  have h2 : ∀ n, ∀ y ∈ I ^ n, ∃ s ∈ 𝔦 ^ n, (s : A[X]) = monomial n y := by
    intro n
    induction n with
    | zero => intro y _; exact ⟨algebraMap A S y, by simp, by simp⟩
    | succ n ih =>
      intro y hy
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on
        (C := fun y => ∃ s ∈ 𝔦 ^ (n + 1), (s : A[X]) = monomial (n + 1) y) hy ?_ ?_
      · intro a ha b hb
        obtain ⟨s, hs, e⟩ := ih a ha
        obtain ⟨t, ht, e'⟩ := h1 b hb
        refine ⟨s * t, by rw [pow_succ]; exact Ideal.mul_mem_mul hs ht, ?_⟩
        simp [e, e', monomial_mul_monomial]
      · rintro x y ⟨s, hs, e⟩ ⟨t, ht, e'⟩
        exact ⟨s + t, add_mem hs ht, by simp [e, e']⟩
  refine ⟨M, fun y hy => ?_⟩
  obtain ⟨s, hs, e⟩ := h2 M y hy
  have h3 := hM hs M
  rw [e, Polynomial.coeff_monomial_apply, if_pos rfl] at h3
  have h5 := Submodule.mem_colon_singleton.1 h3.2
  rwa [smul_eq_mul] at h5

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesMonomials
