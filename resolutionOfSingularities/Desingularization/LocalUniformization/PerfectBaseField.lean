import Mathlib
namespace Desingularization
class PerfectBaseField (k : Type*) [Field k] : Prop where
  perfect : PerfectField k
instance (priority := 90) PerfectBaseField.instPerfectFieldOfPerfectBaseField (k : Type*) [Field k] [h : PerfectBaseField k] : PerfectField k := h.perfect
instance (priority := 90) PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed (k : Type*) [Field k] [IsAlgClosed k] : PerfectBaseField k :=
  ⟨inferInstance⟩
theorem PerfectBaseField.of_perfectField (k : Type*) [Field k] [PerfectField k] : PerfectBaseField k := ⟨inferInstance⟩
theorem PerfectBaseField.exists_pow_prime_pow_eq (k : Type*) [Field k] [PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (x : k) :
    ∃ z : k, z ^ p ^ e = x := by
  haveI : ExpChar k p := ExpChar.prime Fact.out
  exact ⟨(iterateFrobeniusEquiv k p e).symm x, by
    rw [← iterateFrobenius_def, ← coe_iterateFrobeniusEquiv]; exact (iterateFrobeniusEquiv k p e).apply_symm_apply x⟩
end Desingularization
