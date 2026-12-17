import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PrincipalPullbackGenerators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallIdealsPrincipal (hB : SubalgebraSpecProperties k) : WallIdealsPrincipal k := by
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
  obtain ⟨f, hf0, hfm, hfs, hfu⟩ := PrincipalPullbacks.exists_generator_of_pullbackIdeal_eq_spanIn_singleton hB hl hf'0 hf
  obtain ⟨g, hg0, hgm, hgs, hgu⟩ := PrincipalPullbacks.exists_generator_of_pullbackIdeal_eq_spanIn_singleton hB hl hg'0 hg
  refine ⟨f, g, hf0, hg0, hfs, hgs, ?_, PrincipalPullbacks.pullback_comap_eq_spanIn_singleton i _ _ _ f hf0 hfm hfs,
    PrincipalPullbacks.pullback_comap_eq_spanIn_singleton i _ _ _ g hg0 hgm hgs⟩
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have e : μ ^ M * i g / i f = (μ ^ M * g' / f') * (i g / g') * (i f / f')⁻¹ := by
    rw [inv_div]
    field_simp
  rw [e]
  exact PrincipalPullbacks.isUnitIn_mul (PrincipalPullbacks.isUnitIn_mul hu hgu) (PrincipalPullbacks.isUnitIn_inv hfu)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
