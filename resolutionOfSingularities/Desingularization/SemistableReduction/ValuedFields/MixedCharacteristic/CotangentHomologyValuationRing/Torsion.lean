import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

def projectiveLine (V : Type*) [CommRing V] (p : V) : Prop := ∀ a : V, a ≠ 0 → ∃ N : ℕ, a ∣ p ^ N

theorem pow_smul_eq_zero_of_mem_torsion {V M : Type*} [CommRing V] [AddCommGroup M] [Module V M]
    {p : V} (h1 : projectiveLine V p) [Nontrivial V] {u : M} (hu : u ∈ Submodule.torsion V M) : ∃ N : ℕ, p ^ N • u = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff u).1 hu
  obtain ⟨N, b, hb⟩ := h1 a (nonZeroDivisors.ne_zero a.2)
  refine ⟨N, ?_⟩
  have ha' : (a : V) • u = 0 := ha
  rw [hb, mul_comm, mul_smul, ha', smul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
