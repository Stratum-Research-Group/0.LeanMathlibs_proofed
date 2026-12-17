import Desingularization.SemistableReduction.SeriesFamilies.RestrictionWordReduction
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RankAndRestrictionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.restrictionWordsReduce : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionWordsReduce k := by
  intro A K' _ _ F' c' ξ ρ φ hR z' hz' z hB l hl
  obtain ⟨l₀, rfl, hl₀⟩ := hl
  obtain ⟨l₀', h3, h4⟩ := WordReindexing.exists_forall₂_of_forall₂
    (R3 := fun (m' : PresentationFamily F'.X) p' => p' ∈ m'.presentationsAt z') (R4 := Induces ξ ρ)
    (fun m m' p h1 h2 => (h1 z' hz' z hB).2 p h2) hR.lifts hl₀
  obtain ⟨e, he⟩ := WordReindexing.exists_equiv_composeList_coeff_of_forall₂_induces ξ ρ (List.Forall₂.cons hR.tor h4)
  exact ⟨c'.tor :: l₀', ⟨l₀', rfl, h3⟩, e, he⟩

end Desingularization.SemistableReduction.BallFamilies
