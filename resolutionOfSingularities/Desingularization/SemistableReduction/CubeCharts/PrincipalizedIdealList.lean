import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.IdealNormOfProducts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

def powMulIdeal (t W₁ : Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ → ℕ) (L n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := powIdeal (mulIdeal W₁ (powIdeal t (d n))) (L / n)

def powDivIdeal (D : ℕ → Desingularization.LogRegularModels.IdealSheaf k K) (L n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := powIdeal (D n) (L / n)

def crossSumIdeal (t W₁ : Desingularization.LogRegularModels.IdealSheaf k K) (D : ℕ → Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ → ℕ) (L n m : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K :=
  addIdeal (mulIdeal (powMulIdeal t W₁ d L m) (powDivIdeal D L n)) (mulIdeal (powMulIdeal t W₁ d L n) (powDivIdeal D L m))

def principalizedIdealList (t W₁ J : Desingularization.LogRegularModels.IdealSheaf k K) (D : ℕ → Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ → ℕ) (ν : ℕ) : List (Desingularization.LogRegularModels.IdealSheaf k K) :=
  J :: ((List.range (ν + 1)).flatMap (fun n => [powMulIdeal t W₁ d ν.factorial n, powDivIdeal D ν.factorial n]) ++
    (List.range (ν + 1)).flatMap fun n => (List.range (ν + 1)).map fun m => crossSumIdeal t W₁ D d ν.factorial n m)
end

section
variable (hC : Cubes.NormCalculus k) (A : LocalizedFrame k) {t W₁ J : Desingularization.LogRegularModels.IdealSheaf k A.K} {D : ℕ → Desingularization.LogRegularModels.IdealSheaf k A.K} (d : ℕ → ℕ)
include hC

theorem isStable_powMulIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (L n : ℕ) : A.IsStable (powMulIdeal t W₁ d L n) := by
  have h := (hC.see.st A).2.2
  have hp := (h t t ht ht).2.2 (d n)
  have hm := (h W₁ _ hW₁ hp).1
  exact (h _ _ hm hm).2.2 _

theorem isStable_powDivIdeal (hD : ∀ n, A.IsStable (D n)) (L n : ℕ) : A.IsStable (powDivIdeal D L n) :=
  ((hC.see.st A).2.2 _ _ (hD n) (hD n)).2.2 _

theorem isStable_crossSumIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hD : ∀ n, A.IsStable (D n)) (L n m : ℕ) :
    A.IsStable (crossSumIdeal t W₁ D d L n m) := by
  have h := (hC.see.st A).2.2
  have h1 := (h _ _ (isStable_powMulIdeal hC A d ht hW₁ L m) (isStable_powDivIdeal hC A hD L n)).1
  have h2 := (h _ _ (isStable_powMulIdeal hC A d ht hW₁ L n) (isStable_powDivIdeal hC A hD L m)).1
  exact (h _ _ h1 h2).2.1

theorem isStable_of_mem_principalizedIdealList (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hJ : A.IsStable J) (hD : ∀ n, A.IsStable (D n)) (ν : ℕ) :
    ∀ I ∈ principalizedIdealList t W₁ J D d ν, A.IsStable I := by
  intro I hI
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hI
  rcases hI with rfl | ⟨n, -, hn⟩ | ⟨n, -, m, -, rfl⟩
  · exact hJ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact isStable_powMulIdeal hC A d ht hW₁ _ _
    · exact isStable_powDivIdeal hC A hD _ _
  · exact isStable_crossSumIdeal hC A d ht hW₁ hD _ _ _

theorem powMulIdeal_mem_principalizedIdealList (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : powMulIdeal t W₁ d ν.factorial n ∈ principalizedIdealList t W₁ J D d ν := by
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem powDivIdeal_mem_principalizedIdealList (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : powDivIdeal D ν.factorial n ∈ principalizedIdealList t W₁ J D d ν := by
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem crossSumIdeal_mem_principalizedIdealList (ν : ℕ) {n m : ℕ} (hn : n ≤ ν) (hm : m ≤ ν) :
    crossSumIdeal t W₁ D d ν.factorial n m ∈ principalizedIdealList t W₁ J D d ν := by
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr (Or.inr ⟨n, by omega, m, by omega, rfl⟩)
end

end Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
