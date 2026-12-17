import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointsOverEtaOneOfHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtendingQ
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.UnitBallsOfHenselizationPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilySolvesProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericAtIdentity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EquivarianceOfGenericity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParametersMemHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}
namespace FamilyConjugation

theorem familyPreservesBallNorms_of_conjugationProperty (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationIsLocalIdempotent k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hV : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.ParametersMemHenselization (X := X) (Y := Y))
    (hC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.ConjugationProperty (X := X) (Y := Y)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  have hV0 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]
    exact hV Z D J R₀ A₀ hH i
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_of_mem_valuationChart_ring X.C₁
  have fixv : ∀ i, g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using hu
    · simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using hb j
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have h := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hIsometricExtension : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.IsIsometricExtension Z t g := ⟨hi, hg, hu, hb⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.preservesBallNorms_of_familyPoint_conj hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g hi true
      (fun f hf => hg f ((le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (hK f hf))) fixv
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hIsometricExtension P hP).1),
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.preservesBallNorms_of_familyPoint_conj hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g.symm hi' false
      (fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.symm_eq_parameterFamily_aut_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hIsometricExtension P hP).2)⟩

end FamilyConjugation

theorem familyPreservesBallNorms_of_genericSolutionsCorrespond (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationIsLocalIdempotent k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hV : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.ParametersMemHenselization (X := X) (Y := Y))
    (hPointsExtend : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (hHF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization k Ω) (hGS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GenericSolutionsCorrespond (X := X) (Y := Y)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyPreservesBallNorms (X := X) (Y := Y) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyPreservesBallNorms_of_conjugationProperty hP1 hLF hV (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.conjugationProperty_of_familyProperty hP1 hLF
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyProperty_of_familySolvesProperty hP1 hLF
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familySolvesProperty hP1 hLF hPointsExtend hGS Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.genericAtIdentity
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.equivarianceProperty_of_genericAtIdentity hP1 hLF Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.genericAtIdentity))
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyPreservesGenericPoints_of_pointsOverEtaOne (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyPreservesPointsOverEtaOne_of_existsHenselizationPoint hP1 hLF (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.existsHenselizationPointExtendingQ hP1 hPointsExtend hHF))
        (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyMapsUnitBallsIntoUnitBalls_of_henselizationPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.existsHenselizationPointExtendingQ hP1 hPointsExtend hHF)))) Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.genericAtIdentity
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.equivarianceProperty_of_genericAtIdentity hP1 hLF Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.genericAtIdentity))

end BallNormStability
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
