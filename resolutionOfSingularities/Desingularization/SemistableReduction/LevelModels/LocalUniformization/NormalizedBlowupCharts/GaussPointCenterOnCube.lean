import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizedBlowupAffineChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsCenterOfGaussPointOnCube_of_logTaylorCalculus (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hC : CubeTowers.LogTaylorCalculus vk) (hGE : GaussExtensionProperties vk) (hGC : GaussPointsOfCubes vk)
    (hUM : GaussPointInvariantOfUnitRadius vk) (hQ : CubePointLiesOverUniquePoint vk) (hRS : SemistableChartLogCoordinates vk) : ExistsCenterOfGaussPointOnCube vk := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin hns X A₁ i₁ v η₁ κ hcube hg hκ1 hκ2
  obtain ⟨s, R, hs, hR, hP0, hPd, hPH⟩ := exists_center_gaussExtension_isPrincipalAt hL hFL hC hGC hin X hcube hg
  obtain ⟨-, hG, hnm⟩ := gaussExtension_cube_mem_tube_isGaussPoint_idealNorm hFL hGC hin X hcube hg
  obtain ⟨RX, px, hRX, hcX, hpx, -, hπ⟩ := exists_homogeneous_generator_boundaryIdeal hL A₀ hin.mem.1
  obtain ⟨R₁, RX', px', hR₁, hdR, hc₁, hRX', hcX', hhom', hne', hπ', hπR', hRXR₁', hw, hlocR⟩ :=
    exists_local_structure_of_isCenterOnModel hL hQ hcube hg.1 hin.mem.1 hR
  have hπR := boundaryIdeal_eq_span_singleton_of_dominates_cube hL hQ hcube hg.1 hRX hcX hπ hR₁ hc₁ hlocR hdR
  obtain ⟨l, hword, hlT⟩ := exists_wordAt_of_dominates A₁ hR₁ hdR
  obtain ⟨r, hr⟩ := hin.ne
  have hfrac : IsFractionSubalgebra η.R := (hL.base.pt (isPoint_of_mem hL A₀.F.var hin.mem.1.1)).2.2.1
  obtain ⟨ζ, hζ, -⟩ := hGE.ex ic μ r η ⟨hin.cube.indep, hin.cube.gen⟩ hfrac
    (fun b => lt_trans (Real.exp_pos _) (hin.rng r hr b).1)
  have hnu : ∀ q ∈ l, ¬ IsUnitIn R q.T ∧ q.T ∈ R := by
    intro q hq
    obtain ⟨l', hl', h2⟩ := hword
    obtain rfl : l = l' := (List.cons.inj hl').2
    obtain ⟨m, hm, hqm⟩ := forall₂_exists_of_mem_right h2 hq
    exact ⟨not_isUnitIn_radius_of_isCube hL hQ hC hUM hGC hin hns hr hζ hcube hg.1 hR.2 hm hqm, hlT q hq⟩
  refine ⟨s, R, px, l, hs, hR, hπR, hword, hP0, hPd, hG, by rw [hnm]; exact Real.exp_lt_one_iff.2 (by norm_num),
    hnu, hpx, fun a => hdR.1 (hw a).1, exists_isAffineChart_of_mem_normalizedBlowup hL A₁ hs.1 hR.1, fun γ => ?_⟩
  exact cellRing_map_mem_and_isLocalizationOf hL hQ hRS hGE hGC hin X hcube hg (κ γ) γ (hκ1 γ) (hκ2 γ) hs hR (hPH γ) hRX hcX hπ
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
