import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PrincipalPullbackComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem pullbackPrincipalOnWall (hB : SpecLocalizationProperties vk) : PullbackPrincipalOnWall vk := by
  intro A B i μ N M a b Ξ _ _ _ _ _ R' hR'
  obtain ⟨hnbl, f', g', hf, hg, hu⟩ := hR'
  have hl : IsLocalSubalgebra R' := by
    obtain ⟨R, _, j, _, _, affineChart, _, hsp, _⟩ := hnbl
    exact (hB.spec_iff.mp hsp).1
  have hf'0 : f' ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, div_zero]
  have hg'0 : g' ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, mul_zero, zero_div]
  obtain ⟨f, hf0, hfm, hfs, hfu⟩ := PullbacksAlongComap.exists_pullbackIdeal_eq_span_singleton_image hB hl hf'0 hf
  obtain ⟨g, hg0, hgm, hgs, hgu⟩ := PullbacksAlongComap.exists_pullbackIdeal_eq_span_singleton_image hB hl hg'0 hg
  refine ⟨f, g, hf0, hg0, hfs, hgs, ?_, PullbacksAlongComap.pullback_comap_eq_span_singleton i _ _ _ f hf0 hfm hfs,
    PullbacksAlongComap.pullback_comap_eq_span_singleton i _ _ _ g hg0 hgm hgs⟩
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have e : μ ^ M * i g / i f = (μ ^ M * g' / f') * (i g / g') * (i f / f')⁻¹ := by
    rw [inv_div]
    field_simp
  rw [e]
  exact PullbacksAlongComap.isUnitIn_mul (PullbacksAlongComap.isUnitIn_mul hu hgu) (PullbacksAlongComap.isUnitIn_inv hfu)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
