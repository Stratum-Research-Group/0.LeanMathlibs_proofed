import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u}
  [CommRing O] [CharP O p] [PerfectRing O p] [Algebra k (WittVector p O)]

theorem good_of_snc {π : IdealSheaf k K'} {R : Subalgebra k K'} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegular π R :=
  (isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal h).1

theorem mem_tube_of_mem_normSphere_of_isCenteredAt {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {V : PointSpace k K'} {w : LocalSeminorm k K'} (hwL : w ∈ F.normSphere) {R : Subalgebra k K'}
    (hR : R ∈ V) (c : w.IsCentredAt R) : w ∈ F.tube V :=
  ⟨hwL.1.1, hwL.1.2.1, R, hR, c⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
