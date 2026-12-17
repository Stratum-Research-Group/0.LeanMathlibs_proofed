import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LetterExtension
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
attribute [local instance] Classical.propDecidable

noncomputable def chosenBelow (ν : ℕ → Λ → K) (l : ℕ) : Finset K := (Finset.range l).biUnion fun l' => Finset.univ.image (ν l')

noncomputable def supValuation (v : Valuation K ℝ≥0) (ν : ℕ → Λ → K) (l : ℕ) : ℝ≥0 := (chosenBelow ν l).sup fun x => v x

theorem chosenBelow_congr {ν ν' : ℕ → Λ → K} {l : ℕ} (h : ∀ l' < l, ν' l' = ν l') : chosenBelow ν' l = chosenBelow ν l := by
  unfold chosenBelow
  exact Finset.biUnion_congr rfl fun l' hl' => by simp only [h l' (Finset.mem_range.1 hl')]

theorem mem_chosenBelow_iff {ν : ℕ → Λ → K} {l : ℕ} {x : K} : x ∈ chosenBelow ν l ↔ ∃ l' < l, ∃ a, ν l' a = x := by
  simp [chosenBelow]

theorem valuation_le_supValuation_of_mem_chosenBelow {ν : ℕ → Λ → K} {l : ℕ} {x : K} (hx : x ∈ chosenBelow ν l) : v x ≤ supValuation v ν l :=
  Finset.le_sup (f := fun x => v x) hx

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
