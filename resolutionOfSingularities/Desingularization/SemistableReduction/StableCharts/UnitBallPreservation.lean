import Desingularization.SemistableReduction.StableCharts.NearbyExtension
import Desingularization.SemistableReduction.StableCharts.NearbyPointExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem extendsNearby : ExtendsNearby (X := X) (Y := Y) := by
  intro Z g E hB hCo hAΩ hAk σ₀ h₀ h₀' π hs t ht
  haveI := hCo
  haveI := hAΩ
  haveI := hAk
  exact TowerExtensions.CompatibleAutomorphisms.exists_isPoint_extension_near hB E σ₀ h₀ h₀' π hs t ht

theorem familyPreservesUnitBalls_of_existsSecondChartPoint (hQP : ExistsSecondChartPoint (X := X) (Y := Y)) : FamilyPreservesUnitBalls (X := X) (Y := Y) :=
  familyPreservesUnitBalls_of_extendsNearby hQP extendsNearby

end
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
