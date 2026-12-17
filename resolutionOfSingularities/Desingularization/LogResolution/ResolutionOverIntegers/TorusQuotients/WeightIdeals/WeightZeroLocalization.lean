import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {T : K''} {E : Subalgebra k K''}

theorem isLocalization_away [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hT : T ≠ 0) {a : K''} (ha : a ∈ weightZeroPart (K' := K') E)
    (ha0 : a ≠ 0) (hBC : weightZeroPart (K' := K') E ≤ weightZeroPart (K' := K') (away E a)) :
    letI := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
    IsLocalization.Away (⟨a, ha⟩ : weightZeroPart (K' := K') E) (weightZeroPart (K' := K') (away E a)) := by
  let _ := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  have haE := weightZeroPart_le (K' := K') E ha
  have haw := ((mem_weightZeroPart_iff (T := T)).1 ha).2
  have hinv : a⁻¹ ∈ weightZeroPart (K' := K') (away E a) :=
    (mem_weightZeroPart_iff (T := T)).2 ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E a, hasWeight_congr (by simp) (hasWeight_inv haw)⟩
  unfold IsLocalization.Away
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (IsUnit.of_mul_eq_one (b := ⟨a⁻¹, hinv⟩) ?_)
    apply Subtype.ext
    show a * a⁻¹ = 1
    exact mul_inv_cancel₀ ha0
  · intro z
    have hz := (mem_weightZeroPart_iff (T := T)).1 z.2
    obtain ⟨n, hn⟩ := (hB.mem_away haE ha0).1 hz.1
    have hnw : a ^ n * (z : K'') ∈ weightZeroPart (K' := K') E :=
      (mem_weightZeroPart_iff (T := T)).2 ⟨hn, hasWeight_congr (by ring) (hasWeight_mul hT (hasWeight_pow haw n) hz.2)⟩
    refine ⟨(⟨a ^ n * z, hnw⟩, ⟨⟨a, ha⟩ ^ n, n, rfl⟩), ?_⟩
    apply Subtype.ext
    show (z : K'') * a ^ n = a ^ n * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
