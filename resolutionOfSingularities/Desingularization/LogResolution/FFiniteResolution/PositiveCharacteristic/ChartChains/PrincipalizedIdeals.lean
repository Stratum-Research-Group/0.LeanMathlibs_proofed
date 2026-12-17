import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.IdealNormProducts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

def weightedPowIdeal (t W₁ : IdealSheaf k K) (d : ℕ → ℕ) (L n : ℕ) : IdealSheaf k K := powIdeal (mulIdeal W₁ (powIdeal t (d n))) (L / n)

def powDivIdeal (D : ℕ → IdealSheaf k K) (L n : ℕ) : IdealSheaf k K := powIdeal (D n) (L / n)

def crossSumIdeal (t W₁ : IdealSheaf k K) (D : ℕ → IdealSheaf k K) (d : ℕ → ℕ) (L n m : ℕ) : IdealSheaf k K :=
  addIdeal (mulIdeal (weightedPowIdeal t W₁ d L m) (powDivIdeal D L n)) (mulIdeal (weightedPowIdeal t W₁ d L n) (powDivIdeal D L m))

def principalizedIdeals (t W₁ J : IdealSheaf k K) (D : ℕ → IdealSheaf k K) (d : ℕ → ℕ) (ν : ℕ) : List (IdealSheaf k K) :=
  J :: ((List.range (ν + 1)).flatMap (fun n => [weightedPowIdeal t W₁ d ν.factorial n, powDivIdeal D ν.factorial n]) ++
    (List.range (ν + 1)).flatMap fun n => (List.range (ν + 1)).map fun m => crossSumIdeal t W₁ D d ν.factorial n m)
end

section
variable (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {t W₁ J : IdealSheaf k A.K} {D : ℕ → IdealSheaf k A.K} (d : ℕ → ℕ)
include hC

theorem isStable_weightedPowIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (L n : ℕ) : A.IsStable (weightedPowIdeal t W₁ d L n) := by
  have h := (hC.see.st A).2.2
  exact (h _ _ (h W₁ _ hW₁ ((h t t ht ht).2.2 (d n))).1 (h W₁ _ hW₁ ((h t t ht ht).2.2 (d n))).1).2.2 _

theorem isStable_powDivIdeal (hD : ∀ n, A.IsStable (D n)) (L n : ℕ) : A.IsStable (powDivIdeal D L n) :=
  ((hC.see.st A).2.2 _ _ (hD n) (hD n)).2.2 _

theorem isStable_pairIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hD : ∀ n, A.IsStable (D n)) (L n m : ℕ) :
    A.IsStable (crossSumIdeal t W₁ D d L n m) := by
  have h := (hC.see.st A).2.2
  exact (h _ _ (h _ _ (isStable_weightedPowIdeal hC A d ht hW₁ L m) (isStable_powDivIdeal hC A hD L n)).1
    (h _ _ (isStable_weightedPowIdeal hC A d ht hW₁ L n) (isStable_powDivIdeal hC A hD L m)).1).2.1

theorem isStable_of_mem_principalizedIdeals (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hJ : A.IsStable J) (hD : ∀ n, A.IsStable (D n)) (ν : ℕ) :
    ∀ I ∈ principalizedIdeals t W₁ J D d ν, A.IsStable I := by
  intro I hI
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hI
  rcases hI with rfl | ⟨n, -, hn⟩ | ⟨n, -, m, -, rfl⟩
  · exact hJ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact isStable_weightedPowIdeal hC A d ht hW₁ _ _
    · exact isStable_powDivIdeal hC A hD _ _
  · exact isStable_pairIdeal hC A d ht hW₁ hD _ _ _

theorem weightedPowIdeal_mem_principalizedIdeals (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : weightedPowIdeal t W₁ d ν.factorial n ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem powDivIdeal_mem_principalizedIdeals (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : powDivIdeal D ν.factorial n ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem pairIdeal_mem_principalizedIdeals (ν : ℕ) {n m : ℕ} (hn : n ≤ ν) (hm : m ≤ ν) :
    crossSumIdeal t W₁ D d ν.factorial n m ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr (Or.inr ⟨n, by omega, m, by omega, rfl⟩)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
