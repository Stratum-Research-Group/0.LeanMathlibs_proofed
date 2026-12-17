import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealCosupport
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallValuationCentersMap
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.weightZeroIdealCosupported_of_coherentIdealProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealCosupported k := by
  intro A B i μ N M a b Ξ hc hM _ hb hΞ R₀ hR₀ x hx
  obtain ⟨Rc, hRc, j, -, -, A', -, hsp, hd⟩ := hR₀.1
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hsp).1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hBv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have htRc : t ∈ Rc :=
    (hI.at_pt (WallValuations.isOpenIn_self hV hXv) A.F.idl hRc).1 (by rw [ht]; exact WallValuations.mem_spanIn_of_mem rfl)
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn B.space Ξ B.F.π := by
    intro R hR
    have h := hΞ.1.2.2 R hR
    rwa [hI.pull_self hBv B.F.idl hR] at h
  obtain ⟨M₀, hM₀⟩ := hI.pow_le hBv hΞ.1.1 B.F.idl hcos
  have hpow : t ^ (M₀ * M) ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R₀ := by
    refine ⟨R₀.pow_mem (hd.1 htRc) _, fun O hO => ?_⟩
    obtain ⟨R'', hR''X, hdO, hit⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.exists_center_of_mem_wallValuations hB hV hI hc hM hb hR₀ hRc hloc hd ht hO
    have h1 : i t ^ M₀ ∈ Ξ R'' :=
      hM₀ M₀ le_rfl R'' hR''X (Submodule.pow_mem_pow _ (Submodule.subset_span hit) M₀)
    have h2 : i t ^ M₀ ∈ Desingularization.LogRegularModels.pullback B.space Ξ O := WallValuations.mem_spanIn_of_mem ⟨R'', hR''X, hdO, h1⟩
    rw [map_pow, pow_mul]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span h2) M
  have hx' : x ∈ Desingularization.LogRegularModels.spanIn R₀ {t} := by
    have e : A.uniformizerIdeal R₀ = Desingularization.LogRegularModels.spanIn R₀ (A.F.π Rc) := hI.pull_at hXv hRc hloc hd
    have h3 : x ∈ Desingularization.LogRegularModels.spanIn R₀ (A.F.π Rc) := by rw [← e]; exact hx
    rw [ht] at h3
    exact WallValuations.spanIn_spanIn_subset hd.1 h3
  obtain ⟨r, hr, rfl⟩ := WallValuations.mem_spanIn_singleton.mp hx'
  refine ⟨R₀.mul_mem hr (hd.1 htRc), M₀ * M, ?_⟩
  rw [mul_pow]
  exact WallValuations.mul_mem_spanIn (R₀.pow_mem hr _) (WallValuations.mem_spanIn_of_mem hpow)

end Desingularization.SemistableReduction.BallFamilies
