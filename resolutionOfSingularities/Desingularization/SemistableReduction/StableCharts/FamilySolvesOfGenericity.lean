import Desingularization.SemistableReduction.StableCharts.AdditiveSystemRelationsOnAdjoinedTuples
import Desingularization.SemistableReduction.StableCharts.PointsExtendNearAutomorphism
import Desingularization.SemistableReduction.StableCharts.AdditiveSystemsOverAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem familySolves_of_genericityOfSolutions (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω)
    (hGS : AdditiveSystems.GenericityOfSolutions (X := X) (Y := Y)) (hGI : IsGenericAtIdentity (X := X) (Y := Y))
    (hEq : IsEquivariantAtIdentity (X := X) (Y := Y)) : FamilySolves (X := X) (Y := Y) := by
  have hPN := AdditiveSystems.pointsExtendNearAutomorphism_of_isEquivariantAtIdentity hP1 hLF hPointsExtend hGI hEq
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAC, -, -, hp, -⟩ := id hH
  haveI : IsAlgClosed Ω := hAC
  have hSys : AdditiveSystems.AdditiveSystemsSolvable p Ω := AdditiveSystems.additiveSystemsSolvable_of_isAlgClosed p hp.two_le
  exact ⟨fun P hP => AdditiveSystems.exists_additiveSystemRelation_familyPoint_true hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG P hP,
    fun Q hQ => AdditiveSystems.exists_additiveSystemRelation_familyPoint_false hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG Q hQ⟩

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
