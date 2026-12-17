import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def integerSubalgebra (M : IntermediateField k Ω) (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    Subalgebra k Ω where
  carrier := normLeOneIn M
  mul_mem' {a b} ha hb := ⟨M.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  add_mem' {a b} ha hb := ⟨M.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' c := ⟨M.algebraMap_mem c, hk c⟩

theorem coe_integerSubalgebra (M : IntermediateField k Ω) (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    (integerSubalgebra M hk : Set Ω) = normLeOneIn M := rfl

end Foliation.Curves.Local.Derivations
