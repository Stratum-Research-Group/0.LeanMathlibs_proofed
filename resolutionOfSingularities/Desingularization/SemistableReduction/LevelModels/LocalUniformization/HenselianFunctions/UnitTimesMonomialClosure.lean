import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormOneMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsUnitTimesMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (z : Ω) : Prop :=
  ∃ γ : k, γ ≠ 0 ∧ ∃ U, U ∈ S ∧ ‖U‖ = 1 ∧ ∃ e : Fin C.r → ℤ, z = algebraMap k Ω γ * U * ∏ l, C.x l ^ e l

section
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)

theorem IsUnitTimesMonomial.of_mem_of_norm_eq_one {U : Ω} (hU : U ∈ S) (h1 : ‖U‖ = 1) : IsUnitTimesMonomial C S U := ⟨1, one_ne_zero, U, hU, h1, 0, by simp⟩

theorem IsUnitTimesMonomial.algebraMap {γ : k} (hγ : γ ≠ 0) : IsUnitTimesMonomial C S (Algebra.algebraMap k Ω γ) :=
  ⟨γ, hγ, 1, one_mem _, norm_one, 0, by simp⟩

theorem IsUnitTimesMonomial.mul {z z' : Ω} (h : IsUnitTimesMonomial C S z) (h' : IsUnitTimesMonomial C S z') : IsUnitTimesMonomial C S (z * z') := by
  obtain ⟨γ, hγ, U, hU, h1, e, rfl⟩ := h
  obtain ⟨γ', hγ', U', hU', h1', e', rfl⟩ := h'
  refine ⟨γ * γ', mul_ne_zero hγ hγ', U * U', mul_mem hU hU', by rw [norm_mul, h1, h1', one_mul], e + e', ?_⟩
  have : ∏ l, C.x l ^ (e + e') l = (∏ l, C.x l ^ e l) * ∏ l, C.x l ^ e' l := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun l _ => zpow_add₀ (C.valIndep.1 l) _ _)
  rw [this, map_mul]; ring

theorem IsUnitTimesMonomial.zpow (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {z : Ω} (h : IsUnitTimesMonomial C S z) (n : ℤ) : IsUnitTimesMonomial C S (z ^ n) := by
  obtain ⟨γ, hγ, U, hU, h1, e, rfl⟩ := h
  have hUn : U ^ n ∈ S := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact pow_mem hU m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (hinv U hU h1) m
  refine ⟨γ ^ n, zpow_ne_zero _ hγ, U ^ n, hUn, by rw [norm_zpow, h1, one_zpow], fun l => e l * n, ?_⟩
  rw [mul_zpow, mul_zpow, ← Finset.prod_zpow, map_zpow₀]
  congr 1
  exact Finset.prod_congr rfl (fun l _ => (zpow_mul _ _ _).symm)

theorem IsUnitTimesMonomial.prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsUnitTimesMonomial C S (f i)) : IsUnitTimesMonomial C S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact IsUnitTimesMonomial.of_mem_of_norm_eq_one C S (one_mem _) norm_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact IsUnitTimesMonomial.mul C S (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsUnitTimesMonomial.mem_of_norm_eq_one {z : Ω} (h : IsUnitTimesMonomial C S z) (hz : ‖z‖ = 1) : z ∈ S := by
  obtain ⟨γ, hγ, U, hU, h1, e, rfl⟩ := h
  rw [norm_mul, norm_mul, h1, mul_one] at hz
  have hγ0 : ‖Algebra.algebraMap k Ω γ‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 ((map_ne_zero _).2 hγ)
  have hz1 : ‖Algebra.algebraMap k Ω γ‖₊ * ∏ l, normValuation Ω (C.x l) ^ e l = 1 := by
    have : ‖Algebra.algebraMap k Ω γ‖₊ * ‖∏ l, C.x l ^ e l‖₊ = 1 := NNReal.eq (by simpa using hz)
    rw [nnnorm_prod] at this; simp_rw [nnnorm_zpow] at this; exact this
  have hz' : ∏ l, normValuation Ω (C.x l) ^ e l = (normValuation Ω).comap (Algebra.algebraMap k Ω) γ⁻¹ := by
    show _ = ‖Algebra.algebraMap k Ω γ⁻¹‖₊
    rw [map_inv₀, nnnorm_inv]; exact eq_inv_of_mul_eq_one_right hz1
  have he := C.valIndep.2 e γ⁻¹ (inv_ne_zero hγ) hz'
  subst he
  have hγ1 : normValuation Ω (Algebra.algebraMap k Ω γ) ≤ 1 := by
    rw [normValuation_apply]; simpa using hz1.le
  simpa using mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one S hγ1) hU

end

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
