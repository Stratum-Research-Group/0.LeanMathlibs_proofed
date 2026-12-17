import Desingularization.SemistableReduction.CubeCharts.SpanInHomogeneousIdeal
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.GaussExtensionTube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_spanIn_homogeneousIdeal {A₀ Ac A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {i₁ : A₀.K →ₐ[k] A₁.K} (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A₀.K)
    {RX : Subalgebra k A₀.K} {Rc : Subalgebra k Ac.K} {R₁ R : Subalgebra k A₁.K} (hR₁R : R₁ ≤ R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R)
    (hpc : ∀ d, pullAlong ic A₀.space (J d) Rc = Desingularization.LogRegularModels.spanIn Rc (ic '' J d RX))
    (hp1 : ∀ d, pullAlong i₁ A₀.space (J d) R₁ = Desingularization.LogRegularModels.spanIn R₁ (i₁ '' J d RX)) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J Rc, κ x ∈ Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ A₁ i₁ u S J R₁) := by
  intro x hx
  have h1 := map_mem_spanIn_image κ hRcR x hx
  refine spanIn_subset_of_subset_spanIn ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
  obtain ⟨d, hd, g, hg, rfl⟩ := hy
  rw [hpc d] at hg
  have h2 := map_mem_spanIn_image κ hRcR g hg
  have e : κ (g * ∏ b, μ b ^ d b) = κ g * ∏ b, u b ^ d b := by
    rw [map_mul, map_prod]
    simp [map_pow, hκ2]
  rw [e]
  have h3 := mul_mem_spanIn_image_mul h2 (∏ b, u b ^ d b)
  refine spanIn_subset_of_subset_spanIn ?_ h3
  rintro _ ⟨_, ⟨_, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩
  refine spanIn_subset_spanIn_of_le hR₁R (mem_spanIn_of_mem ?_)
  show _ ∈ Desingularization.LogRegularModels.spanIn R₁ _
  refine mem_spanIn_of_mem ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨d, hd, i₁ g', ?_, by rw [hκ1]⟩
  rw [hp1 d]
  exact mem_spanIn_of_mem ⟨g', hg', rfl⟩
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
