import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubePullbackIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InvariantPrincipalCharts
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubePullbackIdeals_of_grading (hCen : CubePointLiesOverUniquePoint vk) (hCh : CubeChartsOverPrincipalChart vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hG : GradedSubalgebraProperties vk) :
    CubePullbackIdeals vk := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP
  obtain ⟨s, -, -, hgp, hcov⟩ := exists_finite_cover_isInvariantPrincipalChart hB hI hG hV F hP
  refine ⟨isSeparatedVariety_cubeModelSpace hB hI hG hV hCh hQ hP, fun J hJ => ⟨?_, ?_, fun G' hi hv => ⟨?_, fun hJi => ?_⟩⟩⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator_of_cover hCh hQ hgp hcov hR'
    have hc := isAffineChart_cubeChartOfGenerator_and_spec_eq hCh hQ (hgp p hp)
    obtain ⟨S, hSf, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hJ p.1 (hgp p hp).chart (hgp p hp).sub
    exact ⟨_, i '' S, hc.1, hRp, hSf.image i, isGeneratedOn_cubeChartOfGenerator_pullbackIdeal hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩,
      ⟨i f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩⟩
  · intro π₀ hcos R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    rw [hpull, hpull]
    exact span_subset_radical (by rintro _ ⟨f, hf, rfl⟩; exact apply_mem_radical_span_image i hd.1 (hcos R hR hf))
  · intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator_of_cover hCh hQ hgp hcov hR'
    have hc := isAffineChart_cubeChartOfGenerator_and_spec_eq hCh hQ (hgp p hp)
    exact ⟨_, hc.1, hc.2.2 G' hi hv, hRp, spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp)⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator_of_cover hCh hQ hgp hcov hR'
    have hc := isAffineChart_cubeChartOfGenerator_and_spec_eq hCh hQ (hgp p hp)
    obtain ⟨S, hSA, hSh, hS⟩ := hJi p.1 (hgp p hp).chart (hgp p hp).inv (hgp p hp).sub
    exact ⟨_, i '' S, hc.1, hc.2.2 G' hi hv, hRp,
      isGeneratedOn_cubeChartOfGenerator_pullbackIdeal hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩, by rintro _ ⟨f, hf, rfl⟩; exact hi f (hSh f hf)⟩

theorem cubeIsFrame_of_cubeOverGoodPointIsGood (hCen : CubePointLiesOverUniquePoint vk) (hCh : CubeChartsOverPrincipalChart vk) (hGood : CubeOverGoodPointIsGood vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk)
    (hI : IdealSheafProperties vk) (hG : GradedSubalgebraProperties vk) : CubeIsFrame vk := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP j' G' hi hv
  obtain ⟨hvar, hJ⟩ := cubePullbackIdeals_of_grading vk hCen hCh hB hV hI hG i ι v N F hQ hP
  obtain ⟨hidl, -, hinv⟩ := hJ F.π F.idl
  obtain ⟨hsp, hπinv⟩ := hinv G' hi hv
  refine ⟨EquivariantVarietyWithBoundary.mk (cubeModelSpace i F.X F.π v N) G' (pullbackIdeal i F.X F.π) hvar hsp hidl (hπinv F.πinv) ?_ F.ϖ F.nrm ?_,
    rfl, rfl, rfl, ?_⟩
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
    have hgR : g ∈ R := idealSheaf_subset hB hV F.var F.idl hR (by rw [hg]; exact Submodule.subset_span rfl)
    obtain ⟨hqe, -⟩ := hqg g hg
    have hR'q : R' ∈ spec (cubeChartOfGenerator i R g v N) := hqe ▸ hsp'
    have hπ' : pullbackIdeal i F.X F.π R' = span R' {i g} := by rw [hpullf, hg, span_image_span_singleton i hd.1]
    have hpt : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt F.var hR
      exact ⟨A, hA, hRA⟩
    exact hGood i ι v N R F.π g (pullbackIdeal i F.X F.π) hQ hpt hgR hg0 hg hgood R' hR'q hd hπ'
  · intro R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    rw [hpull, F.const R hR, span_image_span_singleton i hd.1, i.commutes]
  · intro R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    obtain ⟨g, hg⟩ := hP R hR
    exact ⟨i g, by show pullbackIdeal i F.X F.π R' = _; rw [hpull, hg, span_image_span_singleton i hd.1]⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
