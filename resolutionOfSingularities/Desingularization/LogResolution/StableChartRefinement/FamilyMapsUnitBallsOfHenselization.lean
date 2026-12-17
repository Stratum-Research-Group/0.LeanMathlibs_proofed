import Desingularization.LogResolution.StableChartRefinement.PointsNearExtend
import Desingularization.LogResolution.StableChartRefinement.PointExtensionNear
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem pointsNearExtend : PointsNearExtend (X := X) (Y := Y) := by
  intro Z g E hB hCo hAΩ hAk σ₀ h₀ h₀' π hs t ht
  haveI := hCo
  haveI := hAΩ
  haveI := hAk
  exact ChartDynamics.CompatibleAutomorphisms.exists_isPoint_extension_near hB E σ₀ h₀ h₀' π hs t ht

theorem familyMapsUnitBalls_of_existsPointOfHenselization (hQP : ExistsPointOfHenselization (X := X) (Y := Y)) : FamilyMapsUnitBalls (X := X) (Y := Y) :=
  familyMapsUnitBalls_of_pointsNearExtend hQP pointsNearExtend

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
