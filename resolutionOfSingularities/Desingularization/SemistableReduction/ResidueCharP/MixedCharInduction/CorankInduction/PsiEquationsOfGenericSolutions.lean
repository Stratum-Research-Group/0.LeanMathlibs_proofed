import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilySolvesProperty
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusForward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusBackward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericSolutionsDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DiskPointsExtendNear
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding EquivarianceProperty FamilySolvesProperty GenericAtIdentity AdditiveSystemSolutions.GenericSolutionsCorrespond AdditiveSystemSolutions.pointsNearConjugateExtend AdditiveSystemSolutions.exists_isGeneric_locus_of_isBasePoint AdditiveSystemSolutions.exists_isGeneric_locus_familyPoint_symm_of_isBasePoint familySolvesProperty
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem familySolvesPsiEquations_of_solutionsGenericIff (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hChartPointsExtend : ChartPointsExtendToHenselization k Ω)
    (hGS : GenericSolutions.SolutionsGenericIff (X := X) (Y := Y)) (hGI : GenericAtIdentityPoint (X := X) (Y := Y))
    (hEq : IdentityDiskEquivariant (X := X) (Y := Y)) : FamilySolvesPsiEquations (X := X) (Y := Y) := by
  have hPN := GenericSolutions.diskPointsExtendNearAutomorphism_of_identityDiskEquivariant hP1 hLF hChartPointsExtend hGI hEq
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAC, -, -, hp, -⟩ := id hH
  haveI : IsAlgClosed Ω := hAC
  have hSys : AdditiveSystemSolutions.AdditiveSystemSolvable p Ω := AdditiveSystemSolutions.additiveSystemSolvable p hp.two_le
  exact ⟨fun P hP => GenericSolutions.exists_generic_locus_stable_forward hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG P hP,
    fun Q hQ => GenericSolutions.exists_generic_locus_stable_backward hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG Q hQ⟩

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
