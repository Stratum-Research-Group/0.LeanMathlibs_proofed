import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericParameters
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MonomialVariables
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ExtendedChartTwoPointCentered
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericPushLiesOver
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush

theorem isGaussTuple_of_le {L L' : IntermediateField k Ω} (h : L ≤ L') {M : ℕ} {x : Fin M → Ω} {r : Fin M → ℝ≥0}
    (hx : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L'.val x r) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val x r := by
  refine ⟨hx.1, fun q d => ?_⟩
  have hq := hx.2 (q.map (IntermediateField.inclusion h : L →+* L')) d
  rwa [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at hq

theorem existsDynamics_of_genericPushProperties (hTC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExtensionsCompatible (X := X)) (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GaussTuplesOfGaussBase (X := X) (Y := Y))
    (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericPushPropertiesOfHyps (X := X) (Y := Y)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExistsDynamics (X := X) (Y := Y) := by
  intro Z hB hC hA hAk hZ hGaussAdjoin hGQ hg
  obtain ⟨h3, h4, h5⟩ := H Z hB hC hA hAk hZ hGaussAdjoin hGQ hg
  haveI := hC
  have hL := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.pointUnderLiesInLevelSix_of_isGaussTuple hB Z hGaussAdjoin hGQ
  have hK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.isGaussTuple_of_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z) hGaussAdjoin
  obtain ⟨-, -, hGc, hGs, -⟩ := hGa Z hK
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.genericPushLiesOverEtaOne_of_isGaussTuple hB hTC Z hGs
  have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.genericPushPreservesOverEtaOne_of_exists_isometry hB Z hGaussAdjoin hGQ hGc hg
  refine ⟨{
      Lev := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.level Z
      lev_anti := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.level_succ_subset Z
      small := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.closedBallSubgroup X.e X.ρ
      tiny := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normMulLtOneSubgroup X.e Y.ru
      tiny_le := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normMulLtOneSubgroup_le_closedBallSubgroup Y.ru_gt
      Θ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true
      Θi := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z false
      Θ_lev := fun l hl s hs Q hQ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.theta_mem_level Z true l hl s hs Q hQ
      Θi_lev := fun l hl s hs Q hQ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.theta_mem_level Z false l hl s hs Q hQ
      Θi_Θ := fun s hs Q hQ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.theta_not_theta Z true s hs Q hQ
      Θ_Θi := fun s hs Q hQ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.theta_not_theta Z false s hs Q hQ
      Close := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.AreClose Z
      close_symm := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.areClose_symm Z
      close_add := fun s hs c hc Q hQ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.areClose_theta_theta_add Z s hs c hc Q hQ
      E0 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsConjugateOfIdentity Z
      E1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsConjugateOverGenericPoint Z
      E0_lev := _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_centredIsometryLevel_of_isConjugateOfIdentity hB Z
      Gen := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z
      gen_small := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z
      gen_cls := fun P s s' h hss => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isGenericParameter_of_sub_mem Z P s s' h hss
      gen_E1 := h1
      gen_E1' := h2
      gen_third := h3
      b1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.SameUnitBall Z
      b1_equiv := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.sameUnitBall_equivalence Z
      b1_lev := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_monomialVariablesLevel_of_sameUnitBall hB Z hL
      b1_ball := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.sameUnitBall_of_areClose hB Z hZ
      ball_translate_mapsTo := fun Q c c' Q' hQ hc hcc hb => h4 Q c c' Q' hQ hc hcc hb
      ball_translate_surjOn := fun Q c c' Q'' hQ hc hcc hb => h5 Q c c' Q'' hQ hc hcc hb
    },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s => Iff.rfl, fun s => Iff.rfl⟩

end
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
