import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartPullbackGeneration
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubePullbackIdeals_of_cubeChartsOverPrincipalChart (hCen : CubePointLiesOverUniquePoint k) (hCh : CubeChartsOverPrincipalChart k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hG : GradingProperties k) :
    CubePullbackIdeals k := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP
  obtain ⟨s, -, -, hgp, hcov⟩ := exists_finite_cover_isHomogeneousPrincipalChart hB hI hG hV F hP
  refine ⟨isNormalVariety_cubeExtensionSpace hB hI hG hV hCh hQ hP, fun J hJ => ⟨?_, ?_, fun G' hi hv => ⟨?_, fun hJi => ?_⟩⟩⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator_of_cover hCh hQ hgp hcov hR'
    obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hJ p.1 (hgp p hp).chart (hgp p hp).sub
    exact ⟨_, i '' S, (cubeChartOfGenerator_isChart_spec_eq hCh hQ (hgp p hp)).1, hRp, isGeneratedOn_cubeChartOfGenerator_pullAlong hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩,
      ⟨i f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩⟩
  · intro π₀ hcos R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_dominated_unique_pullAlong_eq hCen hQ hP hR'
    rw [hpull, hpull]
    exact spanIn_subset_radical_of_subset (by rintro _ ⟨f, hf, rfl⟩; exact apply_mem_radical_spanIn_image_of_mem_radical i hd.1 (hcos R hR hf))
  · intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator_of_cover hCh hQ hgp hcov hR'
    exact ⟨_, (cubeChartOfGenerator_isChart_spec_eq hCh hQ (hgp p hp)).1, (cubeChartOfGenerator_isChart_spec_eq hCh hQ (hgp p hp)).2.2 G' hi hv, hRp,
      spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp)⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator_of_cover hCh hQ hgp hcov hR'
    obtain ⟨S, hSA, hSh, hS⟩ := hJi p.1 (hgp p hp).chart (hgp p hp).inv (hgp p hp).sub
    exact ⟨_, i '' S, (cubeChartOfGenerator_isChart_spec_eq hCh hQ (hgp p hp)).1, (cubeChartOfGenerator_isChart_spec_eq hCh hQ (hgp p hp)).2.2 G' hi hv, hRp,
      isGeneratedOn_cubeChartOfGenerator_pullAlong hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩, by rintro _ ⟨f, hf, rfl⟩; exact hi f (hSh f hf)⟩

theorem cubeIsFrame_of_cubeChartsOverPrincipalChart (hCen : CubePointLiesOverUniquePoint k) (hCh : CubeChartsOverPrincipalChart k) (hGood : CubeGoodOfGood k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k)
    (hI : CoherentIdealProperties k) (hG : GradingProperties k) : CubeIsFrame k := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP j' G' hi hv
  obtain ⟨hvar, hJ⟩ := cubePullbackIdeals_of_cubeChartsOverPrincipalChart k hCen hCh hB hV hI hG i ι v N F hQ hP
  obtain ⟨hidl, -, hinv⟩ := hJ F.π F.idl
  obtain ⟨hsp, hπinv⟩ := hinv G' hi hv
  refine ⟨TorusInvariantPair.mk (cubeExtensionSpace i F.X F.π v N) G' (pullAlong i F.X F.π) hvar hsp hidl (hπinv F.πinv) ?_, rfl, rfl, rfl, ?_⟩
  · intro R' hR' h1
    obtain ⟨R, hR, hd, hsp', -, -, -, hpullf, hqg, hone⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
    obtain ⟨h1R, -⟩ := hone h1
    obtain ⟨g, hg⟩ := hP R hR
    have hgood := F.reg R hR h1R
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hg] at h1R
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {(0 : K)} from h1R)
      simp at ha
    have hgR : g ∈ R := ideal_apply_subset_of_mem hB hV F.var F.idl hR (by rw [hg]; exact Submodule.subset_span rfl)
    obtain ⟨hqe, -⟩ := hqg g hg
    have hR'q : R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N) := hqe ▸ hsp'
    have hπ' : pullAlong i F.X F.π R' = Desingularization.LogRegularModels.spanIn R' {i g} := by rw [hpullf, hg, spanIn_image_spanIn_singleton i hd.1]
    have hpt : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt F.var hR
      exact ⟨A, hA, hRA⟩
    exact hGood i ι v N R F.π g (pullAlong i F.X F.π) hQ hpt hgR hg0 hg hgood R' hR'q hd hπ'
  · intro R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_dominated_unique_pullAlong_eq hCen hQ hP hR'
    obtain ⟨g, hg⟩ := hP R hR
    exact ⟨i g, by show pullAlong i F.X F.π R' = _; rw [hpull, hg, spanIn_image_spanIn_singleton i hd.1]⟩

end Desingularization.SemistableReduction.BallFamilies
