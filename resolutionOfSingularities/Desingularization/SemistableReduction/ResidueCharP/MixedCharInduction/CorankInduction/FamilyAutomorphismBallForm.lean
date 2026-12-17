import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPreservesBallNorms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskEquivariance
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamilyOfPsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericIdentityPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FirstPointsOfHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.UnitBallsOfHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.UnitBallsOfExtendNear
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FirstPointsAndBalls
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HenselizationPointOfProductChart
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquationsOfGenericSolutions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusForward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusBackward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericSolutionsDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DiskPointsExtendNear
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGaussHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.AutomorphismBallForms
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallNormStability.familyPreservesBallNorms_of_genericSolutionsCorrespond
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallNormStability.familyPreservesBallNorms_of_genericSolutionsCorrespond
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding FamilyPreservesBallNorms ParametersMemHenselization familyPreservesBallNorms_of_genericSolutionsCorrespond FamilyConjugation.AdditiveSystemSolutions.GenericSolutionsCorrespond FamilyConjugation.familyPreservesBallNorms_of_conjugationProperty FamilyConjugation.conjugationProperty_of_familyProperty FamilyConjugation.familyPreservesPointsOverEtaOne_of_existsHenselizationPoint FamilyConjugation.equivarianceProperty_of_genericAtIdentity FamilyConjugation.familyPreservesGenericPoints_of_pointsOverEtaOne FamilyConjugation.familyProperty_of_familySolvesProperty FamilyConjugation.familySolvesProperty FamilyConjugation.genericAtIdentity FamilyConjugation.familyMapsUnitBallsIntoUnitBalls_of_henselizationPoint FamilyConjugation.existsHenselizationPointExtendingQ
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallNormStability.familyPreservesBallNorms_of_genericSolutionsCorrespond
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding FamilyPreservesBallNorms ParametersMemHenselization familyPreservesBallNorms_of_genericSolutionsCorrespond FamilyConjugation.AdditiveSystemSolutions.GenericSolutionsCorrespond FamilyConjugation.familyPreservesBallNorms_of_conjugationProperty FamilyConjugation.conjugationProperty_of_familyProperty FamilyConjugation.familyPreservesPointsOverEtaOne_of_existsHenselizationPoint FamilyConjugation.equivarianceProperty_of_genericAtIdentity FamilyConjugation.familyPreservesGenericPoints_of_pointsOverEtaOne FamilyConjugation.familyProperty_of_familySolvesProperty FamilyConjugation.familySolvesProperty FamilyConjugation.genericAtIdentity FamilyConjugation.familyMapsUnitBallsIntoUnitBalls_of_henselizationPoint FamilyConjugation.existsHenselizationPointExtendingQ
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding ConjugationProperty familyPreservesBallNorms_of_conjugationProperty preservesBallNorms_of_familyPoint_conj

theorem familyAutomorphismBallForm_of_mapsIdentityDiskToConjugateDisk (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hC : MapsIdentityDiskToConjugateDisk (X := X) (Y := Y)) : FamilyAutomorphismBallForm (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  have hV0 : ∀ i, BallDynamics.allVars Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]; exact hV Z D J R₀ A₀ hH i
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_valuationChart_ring X.C₁
  have fixv : ∀ i, g (BallDynamics.allVars Z i) = BallDynamics.allVars Z i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [BallDynamics.allVars] using hu
    · simpa [BallDynamics.allVars] using hb j
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hIsometricExtension : IsIsometricExtension Z t g := ⟨hi, hg, hu, hb⟩
  refine ⟨preservesBallNorms_of_isometric_conjugation hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g hi true
      (fun f hf => hg f ((le_sup_left : K ≤ adjoinParams K a) (hK f hf))) fixv
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hIsometricExtension P hP).1),
    preservesBallNorms_of_isometric_conjugation hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g.symm hi' false
      (fun f hf => symm_eq_parameterFamily_aut_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hIsometricExtension P hP).2)⟩

end DynamicalFamily

theorem familyAutomorphismBallForm_of_solutionsGenericIff (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hChartPointsExtend : ChartPointsExtendToHenselization k Ω) (hHF : HenselianFunctionValuesMemHenselization k Ω) (hGS : DynamicalFamily.GenericSolutions.SolutionsGenericIff (X := X) (Y := Y)) :
    FamilyAutomorphismBallForm (X := X) (Y := Y) :=
  DynamicalFamily.familyAutomorphismBallForm_of_mapsIdentityDiskToConjugateDisk hP1 hLF hV (DynamicalFamily.mapsIdentityDiskToConjugateDisk_of_existsDynamicalFamily hP1 hLF
    (DynamicalFamily.existsDynamicalFamily_of_familySolvesPsiEquations hP1 hLF
      (DynamicalFamily.familySolvesPsiEquations_of_solutionsGenericIff hP1 hLF hChartPointsExtend hGS DynamicalFamily.genericAtIdentityPoint (DynamicalFamily.identityDiskEquivariant_of_genericAtIdentityPoint hP1 hLF DynamicalFamily.genericAtIdentityPoint))
      (DynamicalFamily.familyPreservesFirstPointsAndBalls_of_firstPoints_unitBalls (DynamicalFamily.familyPreservesFirstPoints_of_existsHenselizationPoint hP1 hLF (DynamicalFamily.existsHenselizationPoint_of_existsProductChart hP1 hChartPointsExtend hHF))
      (DynamicalFamily.familyPreservesUnitBalls_of_existsHenselizationPoint (DynamicalFamily.existsHenselizationPoint_of_existsProductChart hP1 hChartPointsExtend hHF)))) DynamicalFamily.genericAtIdentityPoint
    (DynamicalFamily.identityDiskEquivariant_of_genericAtIdentityPoint hP1 hLF DynamicalFamily.genericAtIdentityPoint))

end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
