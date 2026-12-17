import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericAtIdentityPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGaussHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.AutomorphismBallForms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding FamilyPreservesBallNorms MonomialBoundsOfTorusAutomorphisms ParametersMemHenselization existsStableToricRefinement_of_parametersMemHenselization existsStableToricRefinement_of_genericAtIdentityPoint parametersMemHenselization_of_genericAtIdentityPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem varsIn_of_isGenericIdentity (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hG : GenericAtIdentityPoint (X := X) (Y := Y)) : VarsMemHenselization (X := X) (Y := Y) := by
  classical
  intro Z D J R₀ A₀ hH i
  obtain ⟨h1, -, -, -, h5, -, h7, -, -, -, -, -, -, -, -, -, -, -, -, hBI, -, -, -, -⟩ := id hH
  obtain ⟨⟨S₀, hS₀, -, -, -⟩, -⟩ := hLF _ R₀
  rw [← hS₀]
  by_contra hni
  let P : BallDynamics.ChartPoint Z := ((productChartRing X.C₁ a).val, fun j => if BallDynamics.allVars Z j ∈ S₀ then BallDynamics.allVars Z j else 0)
  have hP : P ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hBI S₀ hS₀ P]
    refine ⟨S₀.val, ⟨fun f => by simp, fun j f _ => ?_⟩, fun f z hfz => hfz, fun j f hf => by
      show ‖(f : Ω) - a j‖ < 1; rw [hf, sub_self, norm_zero]; exact one_pos,
      fun j z hz => ?_⟩
    · simp only [Subalgebra.coe_val, sub_self, map_zero]
      exact (Valuation.pos_iff _).mpr (R₀.valIndep.1 j)
    · show (if BallDynamics.allVars Z j ∈ S₀ then BallDynamics.allVars Z j else 0) = (z : Ω)
      rw [if_pos (hz ▸ z.2)]; exact hz.symm
  have hE0 : D.E0 (BallDynamics.identityPoint Z) := by
    rw [h5]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hGen : D.Gen (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [h7]; exact hG Z
  have h5l := (domainIndependence _ _ D).2.2.2 _ _ P hE0 hGen hP
  rw [h1] at h5l
  have hn : ‖(if BallDynamics.allVars Z i ∈ S₀ then BallDynamics.allVars Z i else 0)‖ = ‖BallDynamics.allVars Z i‖ := h5l.2 i
  have hni' : BallDynamics.allVars Z i ∉ S₀ := hni
  rw [if_neg hni', norm_zero] at hn
  exact hni' (by rw [norm_eq_zero.mp hn.symm]; exact zero_mem _)

theorem existsToricRefinementStable_of_ballForms_of_generic (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hG : GenericAtIdentityPoint (X := X) (Y := Y)) (hFamilyAutomorphismBallForm : FamilyAutomorphismBallForm (X := X) (Y := Y))
    (hBT : TorusAutomorphismBallForm (X := X) (Y := Y)) : BackwardStability.ExistsToricRefinementStable (X := X) (Y := Y) :=
  existsToricRefinementStable_of_ballForms_of_vars hToricRefinementEventuallyStable hStabilityProperties hP1 hLF (varsIn_of_isGenericIdentity hLF hG) hFamilyAutomorphismBallForm hBT

end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
