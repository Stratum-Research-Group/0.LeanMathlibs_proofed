import Desingularization.LogResolution.StableChartRefinement.GenericParameterBounds
import Desingularization.LogResolution.StableChartRefinement.LevelSetOfChartBall
import Desingularization.LogResolution.StableChartRefinement.ExtendedSecondChartPoint
import Desingularization.LogResolution.StableChartRefinement.GenericConjugateOfGaussTuple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

theorem isGaussTuple_of_le {L L' : IntermediateField k Ω} (h : L ≤ L') {M : ℕ} {x : Fin M → Ω} {r : Fin M → ℝ≥0}
    (hx : IsGaussTuple (normValuation Ω) L'.val x r) : IsGaussTuple (normValuation Ω) L.val x r := by
  refine ⟨hx.1, fun q d => ?_⟩
  have hq := hx.2 (q.map (IntermediateField.inclusion h : L →+* L')) d
  rwa [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at hq

theorem dynamicsExists_of_genericDynamicsOfHyps (hTC : ThetaExtensionsCompatible (X := X)) (hGa : GaussTuplesOfAdjunctions (X := X) (Y := Y))
    (H : GenericDynamicsOfHyps (X := X) (Y := Y)) : DynamicsExists (X := X) (Y := Y) := by
  intro Z hB hC hA hAk hZ hGaussTupleAdjoin hGQ hg
  obtain ⟨h3, h4, h5⟩ := H Z hB hC hA hAk hZ hGaussTupleAdjoin hGQ hg
  haveI := hC
  have hL := underPointMemLevelSix hB Z hGaussTupleAdjoin hGQ
  have hK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_of_le (le_adjoinTuple_gaussVariable_gaussVars Z) hGaussTupleAdjoin
  obtain ⟨-, -, hGc, hGs, -⟩ := hGa Z hK
  have h1 := isOverOfGenericConjugate_of_isGaussTuple hB hTC Z hGs
  have h2 := isOverOfGenericIsOver_of_exists_algEquiv hB Z hGaussTupleAdjoin hGQ hGc hg
  refine ⟨{
      Lev := levelSet Z
      lev_anti := levelSet_succ_subset Z
      small := closedBallSubgroup X.e X.ρ
      tiny := normMulLtOneSubgroup X.e Y.ru
      tiny_le := normMulLtOneSubgroup_le_closedBallSubgroup Y.ru_gt
      Θ := thetaMap Z true
      Θi := thetaMap Z false
      Θ_lev := fun l hl s hs Q hQ => thetaMap_mem_levelSet_of_mem_succ Z true l hl s hs Q hQ
      Θi_lev := fun l hl s hs Q hQ => thetaMap_mem_levelSet_of_mem_succ Z false l hl s hs Q hQ
      Θi_Θ := fun s hs Q hQ => thetaMap_not_thetaMap Z true s hs Q hQ
      Θ_Θi := fun s hs Q hQ => thetaMap_not_thetaMap Z false s hs Q hQ
      Close := IsClose Z
      close_symm := isClose_symm Z
      close_add := fun s hs c hc Q hQ => isClose_thetaMap_thetaMap_add Z s hs c hc Q hQ
      E0 := IsConjugateOfIdentity Z
      E1 := IsConjugateOverChartPoint Z
      E0_lev := mem_levelSet_six_of_isConjugateOfIdentity hB Z
      Gen := IsGenericParam Z
      gen_small := mem_closedBallSubgroup_of_isGenericParam Z
      gen_cls := fun P s s' h hss => isGenericParam_of_sub_mem_normMulLtOneSubgroup Z P s s' h hss
      gen_E1 := h1
      gen_E1' := h2
      gen_third := h3
      b1 := SameChartBall Z
      b1_equiv := sameChartBall_equivalence Z
      b1_lev := mem_levelSet_six_of_sameChartBall hB Z hL
      b1_ball := sameChartBall_of_isClose hB Z hZ
      ball_translate_mapsTo := fun Q c c' Q' hQ hc hcc hb => h4 Q c c' Q' hQ hc hcc hb
      ball_translate_surjOn := fun Q c c' Q'' hQ hc hcc hb => h5 Q c c' Q'' hQ hc hcc hb
    },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s => Iff.rfl, fun s => Iff.rfl⟩

end
end ChartDynamics
end Desingularization.LogResolution.PushedBall
