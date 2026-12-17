import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallValuationCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem descentIdealCosupported (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) : DescentIdeals.DescentIdealCosupported vk := by
  intro A B i μ N M a b Ξ hc hM _ hb hΞ R₀ hR₀ x hx
  obtain ⟨Rc, hRc, j, -, -, A', -, hsp, hd⟩ := hR₀.1
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hsp).1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hBv : IsSeparatedVariety B.variety := B.F.var
  have htRc : t ∈ Rc :=
    (hI.at_pt (DescentIdeals.isOpenSubspace_self hV hXv) A.F.idl hRc).1 (by rw [ht]; exact DescentIdeals.mem_span_of_mem rfl)
  have hcos : IsCosupportedIn B.variety Ξ B.F.π := by
    intro R hR
    have h0 := hΞ.1.2.2 R hR
    rwa [hI.pull_self hBv B.F.idl hR] at h0
  obtain ⟨M₀, hM₀⟩ := hI.pow_le hBv hΞ.1.1 B.F.idl hcos
  have hpow : t ^ (M₀ * M) ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
    refine ⟨R₀.pow_mem (hd.1 htRc) _, fun O hO => ?_⟩
    obtain ⟨R'', hR''X, hdO, hit⟩ := DescentIdeals.exists_center_map_mem_boundaryIdeal hB hV hI hc hM hb hR₀ hRc hloc hd ht hO
    have h1 : i t ^ M₀ ∈ Ξ R'' :=
      hM₀ M₀ le_rfl R'' hR''X (Submodule.pow_mem_pow _ (Submodule.subset_span hit) M₀)
    have h2 : i t ^ M₀ ∈ pullback B.variety Ξ O := DescentIdeals.mem_span_of_mem ⟨R'', hR''X, hdO, h1⟩
    rw [map_pow, pow_mul]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span h2) M
  have hx' : x ∈ span R₀ {t} := by
    have e : A.boundaryIdeal R₀ = span R₀ (A.F.π Rc) := hI.pull_at hXv hRc hloc hd
    have h3 : x ∈ span R₀ (A.F.π Rc) := by rw [← e]; exact hx
    rw [ht] at h3
    exact DescentIdeals.span_span_subset hd.1 h3
  obtain ⟨r, hr, rfl⟩ := DescentIdeals.mem_span_singleton.mp hx'
  refine ⟨R₀.mul_mem hr (hd.1 htRc), M₀ * M, ?_⟩
  rw [mul_pow]
  exact DescentIdeals.mul_mem_span (R₀.pow_mem hr _) (DescentIdeals.mem_span_of_mem hpow)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
