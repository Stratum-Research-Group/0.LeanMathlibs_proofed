import Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.FiniteType
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.IntegralClosureMembership
universe u

section

open AlgebraicGeometry
open scoped Pointwise

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.ofIdeal_mul (I J : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) (I * J) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal J :=
  Submodule.map_mul I J (Algebra.ofId A K)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.mem_integralClosureOfBlowupAlgebra_of_mem_adjoin {X G : Set K} {g x : K}
    (hx : x ∈ Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) : x ∈ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g := by
  rw [_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.IntegralClosureMembership
