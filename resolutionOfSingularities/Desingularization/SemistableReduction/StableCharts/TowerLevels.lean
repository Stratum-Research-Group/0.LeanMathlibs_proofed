import Desingularization.SemistableReduction.StableCharts.LetterExtensionToChart
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : Atlas k K v)
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {eΛ : Λ → ℕ}
attribute [local instance] Classical.propDecidable

noncomputable def chosenBelow (ν : ℕ → Λ → K) (l : ℕ) : Finset K := (Finset.range l).biUnion fun l' => Finset.univ.image (ν l')

noncomputable def maxValuationBelow (v : Valuation K ℝ≥0) (ν : ℕ → Λ → K) (l : ℕ) : ℝ≥0 := (chosenBelow ν l).sup fun x => v x

variable {F 𝒜}

theorem chosenBelow_congr {ν ν' : ℕ → Λ → K} {l : ℕ} (h : ∀ l' < l, ν' l' = ν l') : chosenBelow ν' l = chosenBelow ν l := by
  unfold chosenBelow
  exact Finset.biUnion_congr rfl fun l' hl' => by simp only [h l' (Finset.mem_range.1 hl')]

theorem mem_chosenBelow {ν : ℕ → Λ → K} {l : ℕ} {x : K} : x ∈ chosenBelow ν l ↔ ∃ l' < l, ∃ a, ν l' a = x := by
  simp [chosenBelow]

theorem valuation_le_maxValuationBelow {ν : ℕ → Λ → K} {l : ℕ} {x : K} (hx : x ∈ chosenBelow ν l) : v x ≤ maxValuationBelow v ν l :=
  Finset.le_sup (f := fun x => v x) hx

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
