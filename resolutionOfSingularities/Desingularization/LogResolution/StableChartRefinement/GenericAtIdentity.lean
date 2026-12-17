import Desingularization.LogResolution.StableChartRefinement.VariablesInHenselization
import Desingularization.HenselianFunctions.TranslationDisc
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def IsGenericAtIdentity : Prop := ∀ Z : GaussExtension Y, ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)

theorem varsMemHenselization_of_isGenericAtIdentity (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hG : IsGenericAtIdentity (X := X) (Y := Y)) : VarsMemHenselization (X := X) (Y := Y) := by
  classical
  intro Z D J R₀ A₀ hH i
  obtain ⟨h1, -, -, -, h5, -, h7, -, -, -, -, -, -, -, -, -, -, -, -, hBI, -, -, -, -⟩ := id hH
  obtain ⟨⟨S₀, hS₀, -, -, -⟩, -⟩ := hLF κg _ R₀ hBI.1
  rw [← hS₀]
  by_contra hni
  let P : ChartDynamics.Point Z := ((centerSubalgebraSupAdjoin X.C₁ a).val, fun j => if ChartDynamics.allGaussVars Z j ∈ S₀ then ChartDynamics.allGaussVars Z j else 0)
  have hP : P ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hBI.2 S₀ hS₀ P]
    refine ⟨S₀.val, ⟨⟨0, one_pos, fun f => by simp⟩, fun j f _ => ?_⟩, fun f z hfz => hfz, fun j f hf => by
      show ‖(f : Ω) - a j‖ < 1; rw [hf, sub_self, norm_zero]; exact one_pos,
      fun j z hz => ?_⟩
    · simp only [Subalgebra.coe_val, sub_self, map_zero]
      exact (Valuation.pos_iff _).mpr (R₀.valIndep.1 j)
    · show (if ChartDynamics.allGaussVars Z j ∈ S₀ then ChartDynamics.allGaussVars Z j else 0) = (z : Ω)
      rw [if_pos (hz ▸ z.2)]; exact hz.symm
  have hE0 : D.E0 (ChartDynamics.identityPoint Z) := by
    rw [h5]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hGen : D.Gen (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [h7]; exact hG Z
  have h5l := (Desingularization.HenselianFunctions.disc_independent_of_param _ _ D).2.2.2 _ _ P hE0 hGen hP
  rw [h1] at h5l
  have hn : ‖(if ChartDynamics.allGaussVars Z i ∈ S₀ then ChartDynamics.allGaussVars Z i else 0)‖ = ‖ChartDynamics.allGaussVars Z i‖ := h5l.2 i
  have hni' : ChartDynamics.allGaussVars Z i ∉ S₀ := hni
  rw [if_neg hni', norm_zero] at hn
  exact hni' (by rw [norm_eq_zero.mp hn.symm]; exact zero_mem _)

theorem stableToricRefinementExists_of_isGenericAtIdentity (hStableToricRefinementOfBallBound : ExistsStableRefinementOfFull k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hG : IsGenericAtIdentity (X := X) (Y := Y)) (hBallNormTransferFamilies : PreservesBallNormsFamilies (X := X) (Y := Y))
    (hBT : PreservesBallNormsTori (X := X) (Y := Y)) : ChartDynamics.StableToricRefinementExists (X := X) (Y := Y) :=
  stableToricRefinementExists_of_varsMemHenselization hStableToricRefinementOfBallBound hStabilityCriteriaHold hP1 hLF (varsMemHenselization_of_isGenericAtIdentity hLF hG) hBallNormTransferFamilies hBT

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
