import Desingularization.LogResolution.ThickLocalUniformization.Chart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def centerSubalgebra (B : Subalgebra k Ω) : Subalgebra k Ω where
  carrier := centerSet w B
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by simp [h1, h1'], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    have h0' : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by simp [h1, h1'], by rw [div_add_div _ _ h0 h0']⟩
  algebraMap_mem' c := ⟨algebraMap k Ω c, B.algebraMap_mem c, 1, one_mem _, by simp, by simp⟩

def MemIdealSpan (R : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ a : ι → Ω, (∀ i, a i ∈ R) ∧ f = ∑ i, a i * z i

noncomputable def laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : Ω := ∏ i, u i ^ a i

namespace Chart
variable {w} {K K' : IntermediateField k Ω} (C : Chart w K)

def params : Fin C.r ⊕ Fin C.c → Ω := Sum.elim C.x C.y

end Chart
end Desingularization.LogResolution.ValuationCenters
