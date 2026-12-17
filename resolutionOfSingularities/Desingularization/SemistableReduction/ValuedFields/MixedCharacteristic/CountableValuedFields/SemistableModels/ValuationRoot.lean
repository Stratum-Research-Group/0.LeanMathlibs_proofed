import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExtensionBase
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ValuationRoot
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel.ValuationRoots

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_valuation_root {p : ℕ} [Fact p.Prime] [IsAlgClosed k] {u : Ω} {γ : k} (i : ℕ)
    (h : w u ^ p ^ i = w (algebraMap k Ω γ)) : ∃ δ : k, w u = w (algebraMap k Ω δ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ (pow_pos hp.pos i)
  refine ⟨δ, (pow_left_inj₀ zero_le zero_le (pow_ne_zero i hp.ne_zero)).1 ?_⟩
  rw [h, ← hδ, map_pow, map_pow]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel.ValuationRoots
