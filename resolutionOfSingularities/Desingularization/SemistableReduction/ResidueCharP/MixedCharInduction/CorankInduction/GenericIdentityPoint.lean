import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericAtIdentity
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding GenericAtIdentity genericAtIdentity
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem genericAtIdentityPoint : GenericAtIdentityPoint (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ _
  obtain ⟨hu, hs⟩ := MonomialElements.nnnorm_distinguishedVar_and_letterVar Y
  have hu0 : Y.u ≠ 0 := by
    intro h0
    rw [h0, nnnorm_zero] at hu
    exact (ne_of_lt Y.ru_pos) hu
  have h0 : (BallDynamics.identityPoint Z).2 0 = Y.u := by simp [BallDynamics.identityPoint, BallDynamics.allVars]
  have hsu : ∀ i, (Y.s' / fun _ => Y.u : Fin X.e → Ω) i * (BallDynamics.identityPoint Z).2 0 = Y.s' i := by
    intro i
    rw [h0, Pi.div_apply, div_mul_cancel₀ _ hu0]
  refine ⟨by rw [h0], fun i => ?_, fun q d => ?_⟩
  · rw [hsu i]
    have h1 : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, hs i]; rfl
    rw [h1]
  · have e : (fun i => (Y.s' / fun _ => Y.u : Fin X.e → Ω) i * (BallDynamics.identityPoint Z).2 0) = Y.s' :=
      funext hsu
    rw [e]
    exact norm_coeff_le_norm_eval₂_of_isGaussTuple (adjoinedField Z) _ (eval₂_variables_mem_adjoinedField Z) (isGaussTuple_letterVar_adjoinedField Z) q d

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
