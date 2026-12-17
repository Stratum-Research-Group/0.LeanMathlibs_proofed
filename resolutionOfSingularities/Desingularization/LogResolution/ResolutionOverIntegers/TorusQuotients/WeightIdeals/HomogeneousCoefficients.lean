import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightGrading
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {T : K''} {E : Subalgebra k K''}

theorem exists_homogeneous_coeffs_of_mem_spanIn (ht : Transcendental K' T) (hinv : IsWeightInvariant (K' := K') T E) {ι : Type*} [Fintype ι]
    (z : ι → K'') (d : ι → ℤ) (hz : ∀ i, z i ∈ E) (hzw : ∀ i, HasWeight (K' := K') T (d i) (z i)) {m : K''} {l : ℤ}
    (hm : m ∈ E) (hmw : HasWeight (K' := K') T l m) (hms : m ∈ spanIn E (Set.range z)) :
    ∃ e : ι → K'', (∀ i, e i ∈ E ∧ HasWeight (K' := K') T (l - d i) (e i)) ∧ m = ∑ i, z i * e i := by
  classical
  let := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.gradedRing (K' := K') E ht hinv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hms
  let mE : E := ⟨m, hm⟩
  let zE : ι → E := fun i => ⟨z i, hz i⟩
  have hmE : mE = ∑ i, zE i * c i := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [mE]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul]
    show _ = z i * (c i : K'')
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
  let 𝒜 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E
  refine ⟨fun i => ((DirectSum.decompose 𝒜 (c i) (l - d i) : E) : K''), fun i => ⟨(_ : E).2, ?_⟩, ?_⟩
  · exact (DirectSum.decompose 𝒜 (c i) (l - d i)).2
  · have hmg : mE ∈ 𝒜 l := hmw
    have h1 : (DirectSum.decompose 𝒜 mE l : E) = mE := DirectSum.decompose_of_mem_same 𝒜 hmg
    have h2 : (DirectSum.decompose 𝒜 mE l : E) =
        ∑ i, zE i * (DirectSum.decompose 𝒜 (c i) (l - d i) : E) := by
      rw [← GradedRing.proj_apply, hmE, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [GradedRing.proj_apply]
      have hzi : zE i ∈ 𝒜 (d i) := hzw i
      have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := c i) (j := l - d i) hzi
      rw [add_sub_cancel] at this
      exact this
    have h3 := congrArg (fun x : E => (x : K'')) (h1.symm.trans h2)
    simpa [mE, zE] using h3

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
