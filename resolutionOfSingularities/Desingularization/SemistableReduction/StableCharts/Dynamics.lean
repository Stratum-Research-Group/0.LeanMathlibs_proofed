import Desingularization.SemistableReduction.StableCharts.GenericParameters
import Desingularization.SemistableReduction.StableCharts.MonomialVariables
import Desingularization.SemistableReduction.StableCharts.SecondChartLocalPoint
import Desingularization.SemistableReduction.StableCharts.ShiftLiesOver
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics

theorem isGaussTuple_of_le {L L' : IntermediateField k Ω} (h : L ≤ L') {M : ℕ} {x : Fin M → Ω} {r : Fin M → ℝ≥0}
    (hx : IsGaussTuple (normValuation Ω) L'.val x r) : IsGaussTuple (normValuation Ω) L.val x r := by
  refine ⟨hx.1, fun q d => ?_⟩
  have hq := hx.2 (q.map (IntermediateField.inclusion h : L →+* L')) d
  rwa [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at hq

theorem existsDynamics_of_hasGenericShiftDynamics (hTC : TowerExtensionCompatible (X := X)) (hGa : IsGaussTuples (X := X) (Y := Y))
    (H : HasGenericShiftDynamics (X := X) (Y := Y)) : ExistsDynamics (X := X) (Y := Y) := by
  intro Z hB hC hA hAk hZ hGaussTupleAdjoin hGQ hg
  obtain ⟨h3, h4, h5⟩ := H Z hB hC hA hAk hZ hGaussTupleAdjoin hGQ hg
  haveI := hC
  have hL := underPointInLevelSix_of_isGaussTuple hB Z hGaussTupleAdjoin hGQ
  have hK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_of_le (le_adjoinTuple_gaussVariables Z) hGaussTupleAdjoin
  obtain ⟨-, -, hGc, hGs, -⟩ := hGa Z hK
  have h1 := genShiftLiesOverFirst_of_isGaussTuple hB hTC Z hGs
  have h2 := genShiftPreservesOverFirst_of_exists_isometry hB Z hGaussTupleAdjoin hGQ hGc hg
  refine ⟨{
      Lev := levelSet Z
      lev_anti := levelSet_succ_subset Z
      small := normBall X.e X.ρ
      tiny := tinyBall X.e Y.ru
      tiny_le := tinyBall_le_normBall Y.ru_gt
      Θ := actParameter Z true
      Θi := actParameter Z false
      Θ_lev := fun l hl s hs Q hQ => actParameter_mem_levelSet Z true l hl s hs Q hQ
      Θi_lev := fun l hl s hs Q hQ => actParameter_mem_levelSet Z false l hl s hs Q hQ
      Θi_Θ := fun s hs Q hQ => actParameter_not_actParameter Z true s hs Q hQ
      Θ_Θi := fun s hs Q hQ => actParameter_not_actParameter Z false s hs Q hQ
      Close := Close Z
      close_symm := close_symm Z
      close_add := fun s hs c hc Q hQ => close_actParameter_add Z s hs c hc Q hQ
      E0 := IsConjugateOfIdentity Z
      E1 := IsConjugateOfLaterIdentity Z
      E0_lev := mem_levelSet_six_of_isConjugateOfIdentity hB Z
      Gen := IsGenericParameter Z
      gen_small := mem_normBall_of_isGenericParameter Z
      gen_cls := fun P s s' h hss => isGenericParameter_of_sub_mem_tinyBall Z P s s' h hss
      gen_E1 := h1
      gen_E1' := h2
      gen_third := h3
      b1 := SameUnitBall Z
      b1_equiv := sameUnitBall_equivalence Z
      b1_lev := mem_levelSet_six_of_sameUnitBall hB Z hL
      b1_ball := sameUnitBall_of_close hB Z hZ
      ball_translate_mapsTo := fun Q c c' Q' hQ hc hcc hb => h4 Q c c' Q' hQ hc hcc hb
      ball_translate_surjOn := fun Q c c' Q'' hQ hc hcc hb => h5 Q c c' Q'' hQ hc hcc hb
    },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s => Iff.rfl, fun s => Iff.rfl⟩

end
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
