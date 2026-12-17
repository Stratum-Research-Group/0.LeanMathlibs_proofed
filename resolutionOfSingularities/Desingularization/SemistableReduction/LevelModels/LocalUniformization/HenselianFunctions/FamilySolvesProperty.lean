import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointSymmGenericLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointsNearConjugateExtend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystemSolvable
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem familySolvesProperty (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hPointsExtend : ChartPointsExtendToHenselization k Ω)
    (hGS : AdditiveSystemSolutions.GenericSolutionsCorrespond (X := X) (Y := Y)) (hGI : GenericAtIdentity (X := X) (Y := Y))
    (hEq : EquivarianceProperty (X := X) (Y := Y)) : FamilySolvesProperty (X := X) (Y := Y) := by
  have hPN := AdditiveSystemSolutions.pointsNearConjugateExtend hP1 hLF hPointsExtend hGI hEq
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAC, -, -, hp, -⟩ := id hH
  haveI : IsAlgClosed Ω := hAC
  have hSys : AdditiveSystemSolutions.AdditiveSystemSolvable p Ω := AdditiveSystemSolutions.additiveSystemSolvable p hp.two_le
  exact ⟨fun P hP => AdditiveSystemSolutions.exists_isGeneric_locus_of_isBasePoint hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG P hP,
    fun Q hQ => AdditiveSystemSolutions.exists_isGeneric_locus_familyPoint_symm_of_isBasePoint hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG Q hQ⟩

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
