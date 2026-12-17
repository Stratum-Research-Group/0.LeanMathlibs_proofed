import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumRestriction
import Desingularization.SemistableReduction.TaylorPolydiscs.ProjectiveTensorNorm
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TensorSpectrumPoints

theorem eq_of_isIntegral_of_le {A D : Type*} [CommRing A] [CommRing D] [IsDomain D] [Nontrivial A]
    (f : A →+* D) (hf : f.IsIntegral) (y τ : D → ℝ) (hy0 : ∀ z, 0 ≤ y z) (hτ0 : ∀ z, 0 ≤ τ z)
    (hy : ∀ a b, y (a * b) = y a * y b) (hτ : ∀ a b, τ (a * b) = τ a * τ b)
    (hle : ∀ z, y z ≤ τ z) (hA : ∀ a, y (f a) = τ (f a)) (hpos : ∀ a, a ≠ 0 → 0 < τ (f a)) :
    y = τ := by
  funext h
  by_cases h0 : h = 0
  · subst h0
    have := hA 0
    rwa [map_zero] at this
  letI := f.toAlgebra
  have hint : IsIntegral A h := hf h
  have hne := Ideal.comap_ne_bot_of_integral_mem (I := Ideal.span {h}) h0
    (Ideal.subset_span rfl) hint
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hne
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at ha
  obtain ⟨h', hh'⟩ := ha
  have hfa : f a = h' * h := hh'.symm
  have e1 : y (f a) = y h' * y h := by rw [hfa, hy]
  have e2 : τ (f a) = τ h' * τ h := by rw [hfa, hτ]
  have hp := hpos a ha0
  have hτ' : 0 < τ h' := by
    rcases (hτ0 h').lt_or_eq with h1 | h1
    · exact h1
    · rw [e2, ← h1, zero_mul] at hp
      exact absurd hp (lt_irrefl 0)
  refine le_antisymm (hle h) ?_
  by_contra hlt
  push Not at hlt
  have hlt' : y (f a) < τ (f a) := by
    rw [e1, e2]
    calc y h' * y h ≤ τ h' * y h := mul_le_mul_of_nonneg_right (hle h') (hy0 h)
      _ < τ h' * τ h := mul_lt_mul_of_pos_left hlt hτ'
  rw [hA a] at hlt'
  exact lt_irrefl _ hlt'

section
variable {C M N' : Type u} [Field C] [NormedField M] [NormedField N'] [Algebra C M] [Algebra C N']

theorem apply_zero_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') : x 0 = 0 := by
  have := hx.2.2 0 0
  rw [TensorProduct.zero_tmul] at this
  simpa using this

theorem apply_one_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') : x 1 = 1 := by
  have := hx.2.2 1 1
  rw [Algebra.TensorProduct.one_def]
  simpa using this

theorem nonneg_of_mem_tensorSpectrum {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') (z : M ⊗[C] N') : 0 ≤ x z := by
  have hm : x (-z) = x z := by
    have h1 : -z = ((-1 : M) ⊗ₜ[C] (1 : N')) * z := by
      rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def]
      simp
    rw [h1, hx.1, hx.2.2]
    simp
  have key := hx.2.1 z (-z)
  rw [add_neg_cancel, apply_zero_of_mem_tensorSpectrum hx, hm, max_self] at key
  exact key

theorem apply_sum_tmul_le {x : M ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C M N') {d : ℕ} (m : Fin d → M) (c : Fin d → N')
    (hc : ∀ r, ‖c r‖ ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hm : ∀ r, ‖m r‖ ≤ R) :
    x (∑ r, m r ⊗ₜ[C] c r) ≤ R := by
  refine Finset.sum_induction _ (fun z => x z ≤ R) (fun a b ha hb => ?_) ?_ (fun r _ => ?_)
  · exact (hx.2.1 a b).trans (max_le ha hb)
  · rw [apply_zero_of_mem_tensorSpectrum hx]
    exact hR
  · rw [hx.2.2]
    calc ‖m r‖ * ‖c r‖ ≤ R * 1 := mul_le_mul (hm r) (hc r) (norm_nonneg _) hR
      _ = R := mul_one R

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.TensorSpectrumPoints
