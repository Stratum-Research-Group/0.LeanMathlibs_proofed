import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemInverseSolutions
import Desingularization.LogResolution.StableChartRefinement.PointsNearAutomorphismExtend
import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemSolvability
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem familySolvable_of_solutionsPreserveGeneric (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω)
    (hGS : AdditiveSystems.SolutionsPreserveGeneric (X := X) (Y := Y)) (hGI : IsGenericAtIdentity (X := X) (Y := Y))
    (hEq : DomainEquivariant (X := X) (Y := Y)) : FamilySolvable (X := X) (Y := Y) := by
  have hPN := AdditiveSystems.pointsNearAutExtend hP1 hLF hPointsExtend hGI hEq
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAC, -, -, hp, -⟩ := id hH
  haveI : IsAlgClosed Ω := hAC
  have hSys : AdditiveSystems.AdditiveSystemsSolvable p Ω := AdditiveSystems.additiveSystemsSolvable p hp.two_le
  exact ⟨fun P hP => AdditiveSystems.exists_isAdditiveSystemSolution_mapByFamily hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG P hP,
    fun Q hQ => AdditiveSystems.exists_isAdditiveSystemSolution_mapByFamily_symm hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG Q hQ⟩

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
