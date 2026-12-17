import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.IdealNormProducts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

def normalizedProductPow (t W₁ : IdealSheaf vk K) (d : ℕ → ℕ) (L n : ℕ) : IdealSheaf vk K := idealPow (idealMul W₁ (idealPow t (d n))) (L / n)

def normalizedPow (D : ℕ → IdealSheaf vk K) (L n : ℕ) : IdealSheaf vk K := idealPow (D n) (L / n)

def crossSumIdeal (t W₁ : IdealSheaf vk K) (D : ℕ → IdealSheaf vk K) (d : ℕ → ℕ) (L n m : ℕ) : IdealSheaf vk K :=
  idealAdd (idealMul (normalizedProductPow t W₁ d L m) (normalizedPow D L n)) (idealMul (normalizedProductPow t W₁ d L n) (normalizedPow D L m))

def principalizedIdeals (t W₁ J : IdealSheaf vk K) (D : ℕ → IdealSheaf vk K) (d : ℕ → ℕ) (ν : ℕ) : List (IdealSheaf vk K) :=
  J :: ((List.range (ν + 1)).flatMap (fun n => [normalizedProductPow t W₁ d ν.factorial n, normalizedPow D ν.factorial n]) ++
    (List.range (ν + 1)).flatMap fun n => (List.range (ν + 1)).map fun m => crossSumIdeal t W₁ D d ν.factorial n m)
end

section
variable (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) {t W₁ J : IdealSheaf vk A.K} {D : ℕ → IdealSheaf vk A.K} (d : ℕ → ℕ)
include hC

theorem isStableIdeal_normalizedProductPow (ht : A.IsStableIdeal t) (hW₁ : A.IsStableIdeal W₁) (L n : ℕ) : A.IsStableIdeal (normalizedProductPow t W₁ d L n) := by
  have h := (hC.see.st A).2.2
  have htd := (h t t ht ht).2.2 (d n)
  have hm := (h W₁ _ hW₁ htd).1
  exact (h _ _ hm hm).2.2 _

theorem isStableIdeal_normalizedPow (hD : ∀ n, A.IsStableIdeal (D n)) (L n : ℕ) : A.IsStableIdeal (normalizedPow D L n) :=
  ((hC.see.st A).2.2 _ _ (hD n) (hD n)).2.2 _

theorem isStableIdeal_crossSumIdeal (ht : A.IsStableIdeal t) (hW₁ : A.IsStableIdeal W₁) (hD : ∀ n, A.IsStableIdeal (D n)) (L n m : ℕ) :
    A.IsStableIdeal (crossSumIdeal t W₁ D d L n m) := by
  have h := (hC.see.st A).2.2
  exact (h _ _ (h _ _ (isStableIdeal_normalizedProductPow hC A d ht hW₁ L m) (isStableIdeal_normalizedPow hC A hD L n)).1
    (h _ _ (isStableIdeal_normalizedProductPow hC A d ht hW₁ L n) (isStableIdeal_normalizedPow hC A hD L m)).1).2.1

theorem isStableIdeal_of_mem_principalizedIdeals (ht : A.IsStableIdeal t) (hW₁ : A.IsStableIdeal W₁) (hJ : A.IsStableIdeal J) (hD : ∀ n, A.IsStableIdeal (D n)) (ν : ℕ) :
    ∀ I ∈ principalizedIdeals t W₁ J D d ν, A.IsStableIdeal I := by
  intro I hI
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hI
  rcases hI with rfl | ⟨n, -, hn⟩ | ⟨n, -, m, -, rfl⟩
  · exact hJ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact isStableIdeal_normalizedProductPow hC A d ht hW₁ _ _
    · exact isStableIdeal_normalizedPow hC A hD _ _
  · exact isStableIdeal_crossSumIdeal hC A d ht hW₁ hD _ _ _

theorem normalizedProductPow_mem_principalizedIdeals (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : normalizedProductPow t W₁ d ν.factorial n ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem normalizedPow_mem_principalizedIdeals (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : normalizedPow D ν.factorial n ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem crossSumIdeal_mem_principalizedIdeals (ν : ℕ) {n m : ℕ} (hn : n ≤ ν) (hm : m ≤ ν) :
    crossSumIdeal t W₁ D d ν.factorial n m ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr (Or.inr ⟨n, by omega, m, by omega, rfl⟩)
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
