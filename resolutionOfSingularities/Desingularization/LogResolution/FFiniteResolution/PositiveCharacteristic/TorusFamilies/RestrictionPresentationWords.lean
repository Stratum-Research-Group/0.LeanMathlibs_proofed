import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordExpansionEquiv
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem restrictionWordsExist : RestrictionWordsExist k := by
  intro A K' _ _ F' c' ξ ρ φ hR z' hz' z hB l hl
  obtain ⟨l₀, rfl, hl₀⟩ := hl
  obtain ⟨l₀', h3, h4⟩ := WordExpansionReindexing.exists_forall₂_of_forall₂
    (R3 := fun (m' : PresentationFamily F'.X) p' => p' ∈ m'.presentationsAt z') (R4 := InducesPresentation ξ ρ)
    (fun m m' p h1 h2 => (h1 z' hz' z hB).2 p h2) hR.lifts hl₀
  obtain ⟨e, he⟩ := WordExpansionReindexing.exists_equiv_wordExpansion_of_inducesPresentation ξ ρ (List.Forall₂.cons hR.tor h4)
  exact ⟨c'.tor :: l₀', ⟨l₀', rfl, h3⟩, e, he⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
