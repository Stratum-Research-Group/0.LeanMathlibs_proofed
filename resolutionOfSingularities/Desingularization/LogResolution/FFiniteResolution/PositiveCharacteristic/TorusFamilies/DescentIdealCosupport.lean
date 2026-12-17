import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallValuationRingCenters
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem descentIdealCosupported (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) : DescentIdeals.DescentIdealCosupported k := by
  intro A B i μ N M a b Ξ hc hM _ hb hΞ R₀ hR₀ x hx
  obtain ⟨Rc, hRc, j, -, -, A', -, hsp, hd⟩ := hR₀.1
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hsp).1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hBv : IsNormalSeparatedVariety B.space := B.F.var
  have htRc : t ∈ Rc :=
    (hI.at_pt (DescentIdeals.isOpenIn_self hV hXv) A.F.idl hRc).1 (by rw [ht]; exact DescentIdeals.mem_spanIn_of_mem rfl)
  have hcos : IsCosupportedIn B.space Ξ B.F.π := by
    intro R hR
    have hh := hΞ.1.2.2 R hR
    rwa [hI.pull_self hBv B.F.idl hR] at hh
  obtain ⟨M₀, hM₀⟩ := hI.pow_le hBv hΞ.1.1 B.F.idl hcos
  have hpow : t ^ (M₀ * M) ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
    refine ⟨R₀.pow_mem (hd.1 htRc) _, fun O hO => ?_⟩
    obtain ⟨R'', hR''X, hdO, hit⟩ := DescentIdeals.exists_center_dominated_of_mem_wallValuationRings hB hV hI hc hM hb hR₀ hRc hloc hd ht hO
    have h1 : i t ^ M₀ ∈ Ξ R'' :=
      hM₀ M₀ le_rfl R'' hR''X (Submodule.pow_mem_pow _ (Submodule.subset_span hit) M₀)
    have h2 : i t ^ M₀ ∈ pullback B.space Ξ O := DescentIdeals.mem_spanIn_of_mem ⟨R'', hR''X, hdO, h1⟩
    rw [map_pow, pow_mul]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span h2) M
  have hx' : x ∈ spanIn R₀ {t} := by
    have e : A.boundaryIdeal R₀ = spanIn R₀ (A.F.π Rc) := hI.pull_at hXv hRc hloc hd
    have h3 : x ∈ spanIn R₀ (A.F.π Rc) := by rw [← e]; exact hx
    rw [ht] at h3
    exact DescentIdeals.spanIn_spanIn_subset hd.1 h3
  obtain ⟨r, hr, rfl⟩ := DescentIdeals.mem_spanIn_singleton.mp hx'
  refine ⟨R₀.mul_mem hr (hd.1 htRc), M₀ * M, ?_⟩
  rw [mul_pow]
  exact DescentIdeals.mul_mem_spanIn (R₀.pow_mem hr _) (DescentIdeals.mem_spanIn_of_mem hpow)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
