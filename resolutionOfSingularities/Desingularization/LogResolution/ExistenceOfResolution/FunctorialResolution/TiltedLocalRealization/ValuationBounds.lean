import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.LocalCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ValuationBounds
open NNReal

universe u

section

section
variable {A B : Type u} [CommRing A] [CommRing B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_descent_pow (p : ℕ) (e : A →+* B) (F f g : A) (hF : F = (p : A) - f * g) (Q : Ideal B) [hQ : Q.IsPrime]
    (H1 : ∀ b t : B, t ∉ Q → ∃ (a s : A) (u : B), e s ∉ Q ∧ u ∉ Q ∧
      u * (e s * b - t * e a) ∈ Ideal.span {e F}) :
    ∀ (K : ℕ) (b : B), ∃ (a s : A) (u d : B), e s ∉ Q ∧ u ∉ Q ∧
      u * (e s * b - e a) - e f ^ K * d ∈ Ideal.span {((p : ℕ) : B)} := by
  intro K
  induction K with
  | zero =>
    intro b
    have h1 : (1 : B) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h)
    refine ⟨0, 1, 1, b, by rw [map_one]; exact h1, h1, ?_⟩
    simp
  | succ K ih =>
    intro b
    obtain ⟨a, s, u, d, hs, hu, hm⟩ := ih b
    obtain ⟨a', s', u', hs', hu', hm'⟩ := H1 d u hu
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hm
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hm'
    have heF : e F = (p : B) - e f * e g := by rw [hF, map_sub, map_mul, map_natCast]
    rw [heF] at hy
    refine ⟨s' * a + f ^ K * a', s' * s, u * u', -(e g * y), ?_, ?_, ?_⟩
    · rw [map_mul]; exact fun h => (hQ.mem_or_mem h).elim hs' hs
    · exact fun h => (hQ.mem_or_mem h).elim hu hu'
    · refine Ideal.mem_span_singleton'.2 ⟨z * (u' * e s') + y * e f ^ K, ?_⟩
      simp only [map_mul, map_add, map_pow]
      linear_combination (u' * e s') * hz + (e f ^ K) * hy
end

section
variable {B O : Type u} [CommRing B] [CommRing O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.valuation_le_pow (p : ℕ) (v : Valuation O ℝ≥0) (hv1 : ∀ x, v x ≤ 1) (τ : B →+* O) (hp : τ (p : B) = 0)
    (Q : Ideal B) (hQ : ∀ x, x ∈ Q ↔ v (τ x) < 1) (x y u d : B) (K : ℕ) (hu : u ∉ Q)
    (hm : u * x - y ^ K * d ∈ Ideal.span {((p : ℕ) : B)}) : v (τ x) ≤ v (τ y) ^ K := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hm
  have h1 : τ (u * x) = τ (y ^ K * d) := by
    have := congrArg τ hz
    rw [map_mul, hp, mul_zero, map_sub] at this
    exact sub_eq_zero.1 this.symm
  have hu1 : v (τ u) = 1 := le_antisymm (hv1 _) (not_lt.1 fun h => hu ((hQ u).2 h))
  have h2 := congrArg v h1
  simp only [map_mul, map_pow, hu1, one_mul] at h2
  rw [h2]
  exact mul_le_of_le_one_right' (hv1 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.valuation_eq_one_of_not_mem (v : Valuation O ℝ≥0) (hv1 : ∀ x, v x ≤ 1) (τ : B →+* O) (Q : Ideal B)
    (hQ : ∀ x, x ∈ Q ↔ v (τ x) < 1) (u : B) (hu : u ∉ Q) : v (τ u) = 1 :=
  le_antisymm (hv1 _) (not_lt.1 fun h => hu ((hQ u).2 h))
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ValuationBounds
