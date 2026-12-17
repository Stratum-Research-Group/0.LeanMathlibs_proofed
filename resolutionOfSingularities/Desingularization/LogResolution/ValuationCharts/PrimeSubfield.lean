import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts

theorem exists_prime_charP_and_algebraMap_mem_bot (k Ω : Type u) [Field k] [h : Desingularization.LogResolution.IsPerfectPrimeField k] [Field Ω] [Algebra k Ω] :
    ∃ p : ℕ, Fact p.Prime ∧ CharP Ω p ∧ ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω) := by
  refine ⟨ringChar k, ⟨h.charp⟩, charP_of_injective_algebraMap (algebraMap k Ω).injective _, fun c => ?_⟩
  have h1 : (⊥ : Subfield k) ≤ (⊥ : Subfield Ω).comap (algebraMap k Ω) := bot_le
  exact h1 (h.prime c)

end Desingularization.LogResolution.LocalUniformizationCharts
