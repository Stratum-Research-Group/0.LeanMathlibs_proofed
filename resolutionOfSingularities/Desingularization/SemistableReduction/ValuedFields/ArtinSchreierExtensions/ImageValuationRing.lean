import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ImageField
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationComposition
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ImageSubfield
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {σ : Ω ≃+* Ω} {τ : k ≃+* k} {q : ℕ}

section

theorem mem_valuationSubring_iff (h : IsSemistable σ τ) (hO : ∀ a, w (σ a) ≤ 1 ↔ w a ≤ 1) (c : k) : τ c ∈ valuationRing k w ↔ c ∈ valuationRing k w := by
  change τ c ∈ (w.comap (algebraMap k Ω)).integer ↔ c ∈ (w.comap (algebraMap k Ω)).integer
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, Valuation.comap_apply,
    Valuation.comap_apply, ← h c, hO]

noncomputable def embeddingOnValuationRing (h : IsSemistable σ τ) (hO : ∀ a, w (σ a) ≤ 1 ↔ w a ≤ 1) : valuationRing k w →+* valuationRing k w :=
  (τ.toRingHom.comp (valuationRing k w).subtype).codRestrict (valuationRing k w) fun c => (mem_valuationSubring_iff h hO c).2 c.2

theorem coe_restrictIntegers (h : IsSemistable σ τ) (hO : ∀ a, w (σ a) ≤ 1 ↔ w a ≤ 1) (c : valuationRing k w) :
    ((embeddingOnValuationRing h hO c : valuationRing k w) : k) = τ c := rfl

end

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ImageSubfield
