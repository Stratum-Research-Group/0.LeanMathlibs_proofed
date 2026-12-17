import Desingularization.SemistableReduction.SeriesFamilies.PrincipalWallIdeals
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MuGradingWall
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIdealsPrincipal (hB : SubalgebraSpectrumProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k := by
  intro A B i μ N M a b Ξ _ _ _ _ _ R' hR'
  obtain ⟨hnbl, f', g', hf, hg, hu⟩ := hR'
  have hl : IsLocalSubalgebra R' := by
    obtain ⟨R, _, j, _, _, affineChart, _, hsp, _⟩ := hnbl
    exact (hB.spec_iff.mp hsp).1
  have hf'0 : f' ≠ 0 := by intro h; apply hu.2.1; rw [h, div_zero]
  have hg'0 : g' ≠ 0 := by intro h; apply hu.2.1; rw [h, mul_zero, zero_div]
  obtain ⟨f, hf0, hfm, hfs, hfu⟩ := PrincipalPullback.exists_generator_of_pullAlong_eq_spanIn_singleton hB hl hf'0 hf
  obtain ⟨g, hg0, hgm, hgs, hgu⟩ := PrincipalPullback.exists_generator_of_pullAlong_eq_spanIn_singleton hB hl hg'0 hg
  refine ⟨f, g, hf0, hg0, hfs, hgs, ?_, PrincipalPullback.pull_comap_eq_spanIn_singleton i _ _ _ f hf0 hfm hfs,
    PrincipalPullback.pull_comap_eq_spanIn_singleton i _ _ _ g hg0 hgm hgs⟩
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have e : μ ^ M * i g / i f = (μ ^ M * g' / f') * (i g / g') * (i f / f')⁻¹ := by
    rw [inv_div]; field_simp
  rw [e]
  exact PrincipalPullback.isU_mul (PrincipalPullback.isU_mul hu hgu) (PrincipalPullback.isU_inv hfu)

end Desingularization.SemistableReduction.BallFamilies
