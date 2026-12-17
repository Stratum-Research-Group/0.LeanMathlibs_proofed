import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.NormalizedBlowupAffineChart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsCenterOfGaussPointOnCube_of_gaussPointsOfCubes (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) (hGE : GaussExtensionProperties k) (hGC : GaussPointsOfCubes k)
    (hUM : UnitRadiusInvariantUnderUnitBall k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) (hRS : RegularChartLogCoord k) : ExistsCenterOfGaussPointOnCube k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin hns X A₁ i₁ v η₁ κ hcube hg hκ1 hκ2
  obtain ⟨s, R, hs, hR, hP0, hPd, hPH⟩ := exists_isCenterOnModel_isPrincipalAt hL hFL hC hGC hin X hcube hg
  obtain ⟨-, hG, hnm⟩ := cubeGaussExtension_mem_tube_idealNorm_eq_exp hFL hGC hin X hcube hg
  obtain ⟨RX, px, hRX, hcX, hpx, -, hπ⟩ := exists_homogeneous_generator_boundaryIdeal hL A₀ hin.mem.1
  obtain ⟨R₁, RX', px', hR₁, hdR, hc₁, hRX', hcX', hhom', hne', hπ', hπR', hRXR₁', hw, hlocR⟩ :=
    exists_dominated_boundaryIdeal_of_isCenterOnModel hL hQ hcube hg.1 hin.mem.1 hR
  have hπR := boundaryIdeal_eq_spanIn_singleton_of_isCube hL hQ hcube hg.1 hRX hcX hπ hR₁ hc₁ hlocR hdR
  obtain ⟨l, hword, hlT⟩ := exists_wordAt_cons_tor A₁ hR₁ hdR
  obtain ⟨r, hr⟩ := hin.ne
  have hfrac : IsFractionSubalgebra η.R := (hL.base.pt (isPoint_of_mem hL A₀.F.var hin.mem.1.1)).2.2.1
  obtain ⟨ζ, hζ, -⟩ := hGE.ex ic μ r η ⟨hin.cube.indep, hin.cube.gen⟩ hfrac
    (fun b => lt_trans (Real.exp_pos _) (hin.rng r hr b).1)
  have hnu : ∀ q ∈ l, ¬ IsUnitIn R q.T ∧ q.T ∈ R := by
    intro q hq
    obtain ⟨l', hl', h2⟩ := hword
    obtain rfl : l = l' := (List.cons.inj hl').2
    obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_of_mem_right h2 hq
    exact ⟨not_isUnitIn_T_of_isCube hL hQ hC hUM hGC hin hns hr hζ hcube hg.1 hR.2 hm hqm, hlT q hq⟩
  refine ⟨s, R, px, l, hs, hR, hπR, hword, hP0, hPd, hG, by rw [hnm]; exact Real.exp_lt_one_iff.2 (by norm_num),
    hnu, hpx, fun a => hdR.1 (hw a).1, exists_isAffineChart_of_mem_normalizedBlowup hL A₁ hs.1 hR.1, fun γ => ?_⟩
  exact cellChart_map_mem_and_isLocalizationOf hL hQ hRS hGE hGC hin X hcube hg (κ γ) γ (hκ1 γ) (hκ2 γ) hs hR (hPH γ) hRX hcX hπ
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
