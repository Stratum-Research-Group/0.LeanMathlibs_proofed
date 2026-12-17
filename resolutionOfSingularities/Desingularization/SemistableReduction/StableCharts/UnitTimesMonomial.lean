import Desingularization.SemistableReduction.StableCharts.NormOneMonomials
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsUnitTimesMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (z : Ω) : Prop :=
  ∃ U, U ∈ S ∧ ‖U‖ = 1 ∧ ∃ e : Fin C.r → ℤ, z = U * ∏ l, C.x l ^ e l

section
variable {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω)

theorem IsUnitTimesMonomial.of_mem_of_norm_eq_one {U : Ω} (hU : U ∈ S) (h1 : ‖U‖ = 1) : IsUnitTimesMonomial C S U := ⟨U, hU, h1, 0, by simp⟩

theorem IsUnitTimesMonomial.mul {z z' : Ω} (h : IsUnitTimesMonomial C S z) (h' : IsUnitTimesMonomial C S z') : IsUnitTimesMonomial C S (z * z') := by
  obtain ⟨U, hU, h1, e, rfl⟩ := h
  obtain ⟨U', hU', h1', e', rfl⟩ := h'
  refine ⟨U * U', mul_mem hU hU', by rw [norm_mul, h1, h1', one_mul], e + e', ?_⟩
  have : ∏ l, C.x l ^ (e + e') l = (∏ l, C.x l ^ e l) * ∏ l, C.x l ^ e' l := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun l _ => zpow_add₀ (C.valIndep.1 l) _ _)
  rw [this]; ring

theorem IsUnitTimesMonomial.zpow (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {z : Ω} (h : IsUnitTimesMonomial C S z) (n : ℤ) :
    IsUnitTimesMonomial C S (z ^ n) := by
  obtain ⟨U, hU, h1, e, rfl⟩ := h
  have hUn : U ^ n ∈ S := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact pow_mem hU m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (hinv U hU h1) m
  refine ⟨U ^ n, hUn, by rw [norm_zpow, h1, one_zpow], fun l => e l * n, ?_⟩
  rw [mul_zpow, ← Finset.prod_zpow]
  congr 1
  exact Finset.prod_congr rfl (fun l _ => (zpow_mul _ _ _).symm)

theorem IsUnitTimesMonomial.prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsUnitTimesMonomial C S (f i)) :
    IsUnitTimesMonomial C S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact IsUnitTimesMonomial.of_mem_of_norm_eq_one C S (one_mem S) norm_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact IsUnitTimesMonomial.mul C S (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsUnitTimesMonomial.mem_of_norm_eq_one {z : Ω} (h : IsUnitTimesMonomial C S z) (hz : ‖z‖ = 1) : z ∈ S := by
  obtain ⟨U, hU, h1, e, rfl⟩ := h
  rw [norm_mul, h1, one_mul] at hz
  have hz' : ∏ l, normValuation Ω (C.x l) ^ e l = 1 := by
    have : ‖∏ l, C.x l ^ e l‖₊ = 1 := NNReal.eq (by simpa using hz)
    rw [nnnorm_prod] at this; simp_rw [nnnorm_zpow] at this; exact this
  have he := C.valIndep.2 e hz'
  subst he
  simpa using hU

end

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
