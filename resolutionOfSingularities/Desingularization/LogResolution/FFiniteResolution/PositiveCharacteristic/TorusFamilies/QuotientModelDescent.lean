import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdeal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem quotientModelDescends (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCG : ClosureExtensionOfIdeal k) (hQU : QuotientOpenLiesOver k)
    (h1 : DescentIdeals.DescentIdealIsCoherent k) (h2 : DescentIdeals.DescentIdealPreserved k) (h3 : DescentIdeals.DescentIdealCosupported k) (h4 : DescentIdeals.QuotientPointMemBlowup k) : QuotientModelDescends k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, hq⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hrI := h1 A B i μ N M a b Ξ hc hM ha hb hΞ
  refine ⟨DescentIdeals.descentIdeal A B i μ M a b Ξ, ⟨hrI, h2 A B i μ N M a b Ξ hc hM ha hb hΞ⟩,
    h3 A B i μ N M a b Ξ hc hM ha hb hΞ, ?_⟩
  intro R' hR'
  obtain ⟨R₀, hR₀, hdom⟩ := hq R' hR'
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b) := hs.1.1
  have hWv : IsNormalSeparatedVariety (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) := (hN.var hXv hsI).1
  have hUv : IsNormalSeparatedVariety (quotientOpen A N M a b) := hV.openVar A.K _ _ hWv hUo ⟨R₀, hR₀⟩
  obtain ⟨hJ, hJeq, -⟩ := hCG hWv hUv hrI
  have hUU : IsOpenIn (quotientOpen A N M a b) (quotientOpen A N M a b) := ⟨subset_rfl, fun R hR => hUo.2 R hR⟩
  have hsp := (hI.at_pt hUU hrI hR₀).2.1
  obtain ⟨s, hsm, hs0, hspec⟩ := h4 A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' R₀ hR₀ hdom
  have hJR : extendFromOpen (quotientOpen A N M a b) (DescentIdeals.descentIdeal A B i μ M a b Ξ) R₀ =
      spanIn R₀ (DescentIdeals.descentIdeal A B i μ M a b Ξ R₀) := by rw [hJeq R₀ hR₀, hsp]
  exact ((hN.at_pt hWv hJ (hUo.1 hR₀) hJR).mpr ⟨s, hsm, hs0, hspec⟩).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
