import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SmoothLocus
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace LaurentExpansion

variable {Ω : Type u} [Field Ω] {A : Type*} [CommRing A] [Algebra A Ω]

def laurentExpansion (B : Subalgebra A Ω) (ζ : Ω) : Subalgebra A Ω where
  carrier := {g | ∃ (L : ℕ) (Q : Polynomial B), g * ζ ^ L = aeval ζ Q}
  mul_mem' := by
    rintro a b ⟨L, Q, h⟩ ⟨L', Q', h'⟩
    exact ⟨L + L', Q * Q', by rw [map_mul, ← h, ← h', pow_add]; ring⟩
  add_mem' := by
    rintro a b ⟨L, Q, h⟩ ⟨L', Q', h'⟩
    exact ⟨L + L', Q * X ^ L' + Q' * X ^ L, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, ← h, ← h', pow_add]; ring⟩
  algebraMap_mem' c := ⟨0, C (algebraMap A B c), by rw [pow_zero, mul_one, aeval_C]; rfl⟩

theorem mem_laurent_of_mem {B : Subalgebra A Ω} {ζ b : Ω} (hb : b ∈ B) : b ∈ laurentExpansion B ζ :=
  ⟨0, C ⟨b, hb⟩, by rw [pow_zero, mul_one, aeval_C]; rfl⟩

theorem laurent_expansion (S₀ : Subalgebra A Ω) {r : ℕ} (x0' : Ω) (x' : Fin r → Ω) {ζ g : Ω} (hζ : ζ ≠ 0)
    (hg : g ∈ S₀ ⊔ Algebra.adjoin A (insert ζ (insert ζ⁻¹ (insert x0' (Set.range x'))))) :
    g ∈ laurentExpansion (S₀ ⊔ Algebra.adjoin A (insert x0' (Set.range x'))) ζ := by
  have hT : Algebra.adjoin A (insert x0' (Set.range x')) ≤
      S₀ ⊔ Algebra.adjoin A (insert x0' (Set.range x')) :=
    le_sup_right
  refine (sup_le (fun b hb => mem_laurent_of_mem ((le_sup_left :
    S₀ ≤ S₀ ⊔ Algebra.adjoin A (insert x0' (Set.range x'))) hb)) (Algebra.adjoin_le ?_) :
    S₀ ⊔ Algebra.adjoin A (insert ζ (insert ζ⁻¹ (insert x0' (Set.range x')))) ≤ _) hg
  rintro a (rfl | rfl | rfl | ⟨i, rfl⟩)
  · exact ⟨0, X, by simp⟩
  · exact ⟨1, 1, by simp [hζ]⟩
  · exact mem_laurent_of_mem (hT (Algebra.subset_adjoin (Set.mem_insert _ _)))
  · exact mem_laurent_of_mem (hT (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))

theorem laurent_term_mem {S₀ Rp D : Subalgebra A Ω} {r : ℕ} {x' : Fin r → Ω} {ζ v c μ γ : Ω} {α : Fin r → ℤ} {β : ℤ}
    {N j j₀ e : ℕ} (hS : S₀ ≤ D) (hDR : D ≤ Rp) (hz : ζ ^ β ∈ D) (hμ : μ ∈ D)
    (hc : c = v * (γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β))
    (hcase : (∃ g ∈ D, γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = μ * g) ∨ (α = 0 ∧ γ ∈ S₀ ∧ (j : ℤ) - j₀ = e * β))
    (hv : ∃ f₀ ∈ S₀, ∃ P ∈ D, ∃ s ∈ Rp, v = f₀ + μ * P + μ ^ N * s) :
    ∃ f, f ∈ S₀ ∧ ∃ β' : ℤ, ∃ P, P ∈ D ∧ ∃ s, s ∈ Rp ∧
      c = f * ζ ^ β' + μ * P + μ ^ N * s ∧ (f = 0 ∨ (j : ℤ) - j₀ = e * β') := by
  obtain ⟨f₀, hf₀, P, hP, s, hs, rfl⟩ := hv
  rcases hcase with ⟨g, hg, hgm⟩ | ⟨rfl, hγ, hj⟩
  · refine ⟨0, S₀.zero_mem, 0, (f₀ + μ * P) * g * ζ ^ β,
      mul_mem (mul_mem (add_mem (hS hf₀) (mul_mem hμ hP)) hg) hz,
      s * μ * g * ζ ^ β, mul_mem (mul_mem (mul_mem hs (hDR hμ)) (hDR hg)) (hDR hz), ?_, Or.inl rfl⟩
    rw [hc, hgm]
    ring
  · refine ⟨f₀ * γ, mul_mem hf₀ hγ, β, P * γ * ζ ^ β, mul_mem (mul_mem hP (hS hγ)) hz,
      s * γ * ζ ^ β, mul_mem (mul_mem hs (hDR (hS hγ))) (hDR hz), ?_, Or.inr hj⟩
    have h1 : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' (0 : Fin r → ℤ) = 1 := by simp [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial]
    rw [hc, h1]
    ring

end LaurentExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
