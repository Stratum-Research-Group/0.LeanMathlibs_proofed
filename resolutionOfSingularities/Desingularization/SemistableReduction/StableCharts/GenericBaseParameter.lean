import Desingularization.SemistableReduction.StableCharts.BallNormTransferFamilies
import Desingularization.HenselianFunctions.TranslationDisc
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def BaseParamGenericAtId : Prop := ∀ Z : LaterGaussExtension Y, TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u)

theorem varsMemHenselization_of_baseParamGenericAtId (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hG : BaseParamGenericAtId (X := X) (Y := Y)) : VarsMemHenselization (X := X) (Y := Y) := by
  classical
  intro Z D J R₀ A₀ hH i
  obtain ⟨h1, -, -, -, h5, -, h7, -, -, -, -, -, -, -, -, -, -, -, -, hBI, -, -, -, -⟩ := id hH
  obtain ⟨⟨S₀, hS₀, -, -, -⟩, -⟩ := hLF _ R₀
  rw [← hS₀]
  by_contra hni
  let P : TowerExtensions.Point Z := ((productChartRing X.C₁ a).val, fun j => if TowerExtensions.parameterAndGaussVariables Z j ∈ S₀ then TowerExtensions.parameterAndGaussVariables Z j else 0)
  have hP : P ∈ D.disc (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hBI S₀ hS₀ P]
    refine ⟨S₀.val, ⟨fun f => by simp, fun j f _ => ?_⟩, fun f z hfz => hfz, fun j f hf => by
      show ‖(f : Ω) - a j‖ < 1; rw [hf, sub_self, norm_zero]; exact one_pos,
      fun j z hz => ?_⟩
    · simp only [Subalgebra.coe_val, sub_self, map_zero]
      exact (Valuation.pos_iff _).mpr (R₀.valIndep.1 j)
    · show (if TowerExtensions.parameterAndGaussVariables Z j ∈ S₀ then TowerExtensions.parameterAndGaussVariables Z j else 0) = (z : Ω)
      rw [if_pos (hz ▸ z.2)]; exact hz.symm
  have hE0 : D.E0 (TowerExtensions.identityPoint Z) := by
    rw [h5]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hGen : D.Gen (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [h7]; exact hG Z
  have h5l := (Desingularization.HenselianFunctions.disc_independent_of_param _ _ D).2.2.2 _ _ P hE0 hGen hP
  rw [h1] at h5l
  have hn : ‖(if TowerExtensions.parameterAndGaussVariables Z i ∈ S₀ then TowerExtensions.parameterAndGaussVariables Z i else 0)‖ = ‖TowerExtensions.parameterAndGaussVariables Z i‖ := h5l.2 i
  have hni' : TowerExtensions.parameterAndGaussVariables Z i ∉ S₀ := hni
  rw [if_neg hni', norm_zero] at hn
  exact hni' (by rw [norm_eq_zero.mp hn.symm]; exact zero_mem _)

theorem existsStableToricRefinement_of_baseParamGenericAtId (hStableToricRefinementOfBallBound : ExistsStableToricRefinementOfBallBound k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityCriteriaHold k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hG : BaseParamGenericAtId (X := X) (Y := Y)) (hBallNormTransferFamilies : BallNormTransferFamilies (X := X) (Y := Y))
    (hBT : BallNormTransferTori (X := X) (Y := Y)) : TowerExtensions.ExistsStableToricRefinement (X := X) (Y := Y) :=
  existsStableToricRefinement_of_ballNormTransfer hStableToricRefinementOfBallBound hStabilityCriteriaHold hP1 hLF (varsMemHenselization_of_baseParamGenericAtId hLF hG) hBallNormTransferFamilies hBT

end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
