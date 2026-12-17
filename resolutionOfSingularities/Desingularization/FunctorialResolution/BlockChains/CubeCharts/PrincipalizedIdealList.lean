import Desingularization.SemistableReduction.CubeCharts.PrincipalizedIdealList
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.IdealNormOfProducts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

end

section
variable (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {t W₁ J : Desingularization.LogRegularModels.IdealSheaf k A.K} {D : ℕ → Desingularization.LogRegularModels.IdealSheaf k A.K} (d : ℕ → ℕ)
include hC

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powMulIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (L n : ℕ) : A.IsStable (powMulIdeal t W₁ d L n) := by
  have h := (hC.see.st A).2.2
  have hp := (h t t ht ht).2.2 (d n)
  have hm := (h W₁ _ hW₁ hp).1
  exact (h _ _ hm hm).2.2 _

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powDivIdeal (hD : ∀ n, A.IsStable (D n)) (L n : ℕ) : A.IsStable (powDivIdeal D L n) :=
  ((hC.see.st A).2.2 _ _ (hD n) (hD n)).2.2 _

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_crossSumIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hD : ∀ n, A.IsStable (D n)) (L n m : ℕ) :
    A.IsStable (crossSumIdeal t W₁ D d L n m) := by
  have h := (hC.see.st A).2.2
  have h1 := (h _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powMulIdeal hC A d ht hW₁ L m) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powDivIdeal hC A hD L n)).1
  have h2 := (h _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powMulIdeal hC A d ht hW₁ L n) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powDivIdeal hC A hD L m)).1
  exact (h _ _ h1 h2).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_of_mem_principalizedIdealList (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hJ : A.IsStable J) (hD : ∀ n, A.IsStable (D n)) (ν : ℕ) :
    ∀ I ∈ principalizedIdealList t W₁ J D d ν, A.IsStable I := by
  intro I hI
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hI
  rcases hI with rfl | ⟨n, -, hn⟩ | ⟨n, -, m, -, rfl⟩
  · exact hJ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powMulIdeal hC A d ht hW₁ _ _
    · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_powDivIdeal hC A hD _ _
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_crossSumIdeal hC A d ht hW₁ hD _ _ _

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.powMulIdeal_mem_principalizedIdealList (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : powMulIdeal t W₁ d ν.factorial n ∈ principalizedIdealList t W₁ J D d ν := by
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.powDivIdeal_mem_principalizedIdealList (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : powDivIdeal D ν.factorial n ∈ principalizedIdealList t W₁ J D d ν := by
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.crossSumIdeal_mem_principalizedIdealList (ν : ℕ) {n m : ℕ} (hn : n ≤ ν) (hm : m ≤ ν) :
    crossSumIdeal t W₁ D d ν.factorial n m ∈ principalizedIdealList t W₁ J D d ν := by
  simp only [principalizedIdealList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr (Or.inr ⟨n, by omega, m, by omega, rfl⟩)
end

end Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
