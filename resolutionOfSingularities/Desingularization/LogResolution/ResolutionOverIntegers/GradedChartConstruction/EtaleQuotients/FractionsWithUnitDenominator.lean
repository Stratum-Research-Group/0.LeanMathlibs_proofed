import Mathlib

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.UnitDenominatorFractions

variable {k Q : Type u} [Field k] [CommRing Q] [Algebra k Q]

def fractionsWithUnitDenominator (T : Subalgebra k Q) : Subalgebra k Q where
  carrier := {f | ∃ v w, IsUnit w ∧ f * w = v ∧ v ∈ T ∧ w ∈ T}
  mul_mem' := by
    rintro a b ⟨v1, w1, hw1, h1, hv1, hw1T⟩ ⟨v2, w2, hw2, h2, hv2, hw2T⟩
    exact ⟨v1 * v2, w1 * w2, hw1.mul hw2, by rw [← h1, ← h2]; ring, T.mul_mem hv1 hv2, T.mul_mem hw1T hw2T⟩
  add_mem' := by
    rintro a b ⟨v1, w1, hw1, h1, hv1, hw1T⟩ ⟨v2, w2, hw2, h2, hv2, hw2T⟩
    exact ⟨v1 * w2 + v2 * w1, w1 * w2, hw1.mul hw2, by rw [← h1, ← h2]; ring,
      T.add_mem (T.mul_mem hv1 hw2T) (T.mul_mem hv2 hw1T), T.mul_mem hw1T hw2T⟩
  algebraMap_mem' := fun c => ⟨algebraMap k Q c, 1, isUnit_one, mul_one _, T.algebraMap_mem c, T.one_mem⟩

theorem mem_fractionsWithUnitDenominator_of_mem {T : Subalgebra k Q} {y : Q} (hy : y ∈ T) : y ∈ fractionsWithUnitDenominator T :=
  ⟨y, 1, isUnit_one, mul_one _, hy, T.one_mem⟩

theorem mem_fractionsWithUnitDenominator_of_mul_eq_one {T : Subalgebra k Q} {f g : Q} (hf : f ∈ fractionsWithUnitDenominator T) (hgf : g * f = 1) :
    g ∈ fractionsWithUnitDenominator T := by
  obtain ⟨v, w, hw, hfw, hv, hwT⟩ := hf
  have hfu : IsUnit f := ⟨⟨f, g, by rw [mul_comm]; exact hgf, hgf⟩, rfl⟩
  refine ⟨w, v, ?_, ?_, hwT, hv⟩
  · rw [← hfw]; exact hfu.mul hw
  · rw [← hfw, ← mul_assoc, hgf, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients.UnitDenominatorFractions
