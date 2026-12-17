import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.EquivariantDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IntegralClosureMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} (h : R ≤ R') {S S' : Set K} (hS : S ⊆ spanIn R' S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S'
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy => exact Submodule.smul_mem (Submodule.span R' S') (⟨(a : K), h a.2⟩ : R') hy

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem mem_spanIn_singleton_of_div_mem {R : Subalgebra k K} {m x : K} (hm : m ≠ 0) (h : x / m ∈ R) : x ∈ spanIn R {m} :=
  Submodule.mem_span_singleton.2 ⟨⟨x / m, h⟩, by
    show x / m * m = x
    exact div_mul_cancel₀ x hm⟩

theorem div_mem_of_mem_spanIn_singleton {R : Subalgebra k K} {m x : K} (hm : m ≠ 0) (h : x ∈ spanIn R {m}) : x / m ∈ R := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have ha' : (a : K) * m = x := ha
  rw [← ha', mul_div_assoc, div_self hm, mul_one]
  exact a.2
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IntegralClosureMonomial
