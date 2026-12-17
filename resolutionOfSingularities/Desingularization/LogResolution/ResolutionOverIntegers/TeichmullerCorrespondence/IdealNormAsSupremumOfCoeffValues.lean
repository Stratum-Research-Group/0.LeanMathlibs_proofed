import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoordsLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormPowers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

theorem toFun_pow_mul_eq_of_isUnitIn {w : LocalSeminorm Λ Kh} {R' : Subalgebra Λ Kh} (hc : w.IsCentredAt R') {D s : Kh} (hDu : IsUnitIn R' D)
    (hs : s ∈ R') (k : ℕ) : w.v (D ^ k * s) = w.v s := by
  have hDw : D ∈ w.R := hc.1 hDu.1
  rw [w.mul _ (Subalgebra.pow_mem _ hDw k) _ (hc.1 hs), toFun_pow w hDw, toFun_eq_one_of_isUnitIn hc hDu, one_pow, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
