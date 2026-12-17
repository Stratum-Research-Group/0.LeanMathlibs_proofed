import Mathlib
namespace Desingularization.SemistableReduction.RegularModels

class InfinitePerfectField (k : Type*) [Field k] : Prop where
  perfect : PerfectField k

instance (priority := 90) InfinitePerfectField.instPerfectField (k : Type*) [Field k] [h : InfinitePerfectField k] :
    PerfectField k := h.perfect

instance (priority := 90) InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed (k : Type*) [Field k] [IsAlgClosed k] :
    InfinitePerfectField k :=
  ⟨inferInstance⟩

theorem InfinitePerfectField.of_perfectField (k : Type*) [Field k] [PerfectField k] : InfinitePerfectField k :=
  ⟨inferInstance⟩

theorem InfinitePerfectField.exists_pow_char (k : Type*) [Field k] [InfinitePerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) (x : k) :
    ∃ z : k, z ^ p ^ e = x := by
  haveI : ExpChar k p := ExpChar.prime Fact.out
  refine ⟨(iterateFrobeniusEquiv k p e).symm x, ?_⟩
  rw [← iterateFrobenius_def, ← coe_iterateFrobeniusEquiv]
  exact (iterateFrobeniusEquiv k p e).apply_symm_apply x

end Desingularization.SemistableReduction.RegularModels
