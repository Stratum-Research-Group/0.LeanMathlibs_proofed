import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.RankOneValuation

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

def away (O : Subalgebra A K) (t : K) (ht : t ∈ O) : Subalgebra A K where
  carrier := {z | ∃ n : ℕ, t ^ n * z ∈ O}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : t ^ (n + m) * (a * b) = (t ^ n * a) * (t ^ m * b) := by rw [pow_add]; ring
    rw [this]; exact O.mul_mem hn hm
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : t ^ (n + m) * (a + b) = t ^ m * (t ^ n * a) + t ^ n * (t ^ m * b) := by rw [pow_add]; ring
    rw [this]; exact O.add_mem (O.mul_mem (O.pow_mem ht m) hn) (O.mul_mem (O.pow_mem ht n) hm)
  algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, one_mul]; exact O.algebraMap_mem r⟩

theorem le_away (O : Subalgebra A K) (t : K) (ht : t ∈ O) : O ≤ away O t ht :=
  fun z hz => ⟨0, by rw [pow_zero, one_mul]; exact hz⟩

theorem exists_pow_mul_mem (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hmax : ∀ O' : Subalgebra A K, (∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') → O ≤ O' → O' = O ∨ O' = ⊤)
    {t : K} (ht : t ∈ O) (ht0 : t ≠ 0) (hti : t⁻¹ ∉ O) (z : K) : ∃ n : ℕ, t ^ n * z ∈ O := by
  have hle := le_away O t ht
  rcases hmax (away O t ht) (fun x => (hV x).imp (fun h => hle h) (fun h => hle h)) hle with h | h
  · exfalso; apply hti; rw [← h]
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ ht0]; exact O.one_mem⟩
  · have : z ∈ away O t ht := by rw [h]; exact Algebra.mem_top
    exact this

def toValuationSubring (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K :=
  ValuationSubring.ofSubring O.toSubring hV

theorem valuation_le_one_iff (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (x : K) :
    (toValuationSubring O hV).valuation x ≤ 1 ↔ x ∈ O := (toValuationSubring O hV).valuation_le_one_iff x

end Desingularization.SemistableReduction.LevelIdeals.RankOneValuation
