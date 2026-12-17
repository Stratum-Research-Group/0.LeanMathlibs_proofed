import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueKernelUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁]

theorem evalAtT_map_inclusion {C η : Subalgebra Λ K} (h : C ≤ η) (T : K') (g : C[X]) :
    evalAtT η T (g.map (Subalgebra.inclusion h).toRingHom) = evalAtT C T g := by
  rw [evalAtT, evalAtT, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_map]; rfl

theorem evalAtT_mem_nonUnitsIn (hB : ChartAxioms Λ) [FaithfulSMul Λ K'] {C : Subalgebra Λ K} {R' : Subalgebra Λ K'} (hloc : IsLocalSubalgebra R')
    {T : K'} (hTR : T ∈ R') (g : C[X]) (hg : ∀ i, algebraMap K K' (g.coeff i : K) ∈ nonUnitsIn R') :
    evalAtT C T g ∈ nonUnitsIn R' := by
  rw [← hB.nonU_add hloc, evalAtT, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun n _ => ?_
  have := Submodule.smul_mem (Submodule.span R' (nonUnitsIn R')) (⟨T ^ n, pow_mem hTR n⟩ : R')
    (Submodule.subset_span (hg n))
  rw [Subalgebra.smul_def] at this
  simpa [mul_comm] using this

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
