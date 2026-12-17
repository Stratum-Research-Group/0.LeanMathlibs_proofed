import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

theorem algebraMap_mem_piece_zero (x : k) : algebraMap k K x ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem x G.one

theorem pow_mem_piece {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hx

theorem mul_mem_iSup_piece_inf {A : Subalgebra k K} {x y : K}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) (hy : y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) :
    x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := by
  induction hx using Submodule.iSup_induction' with
  | mem l a ha =>
    induction hy using Submodule.iSup_induction' with
    | mem l' b hb =>
      exact Submodule.mem_iSup_of_mem (l + l') ⟨G.mul _ _ _ _ ha.1 hb.1, A.mul_mem ha.2 hb.2⟩
    | zero => simp
    | add b c _ _ hb hc =>
      rw [mul_add]
      exact add_mem hb hc
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact add_mem ha hb

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousAdjoin
