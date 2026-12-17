import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.SpanInImage
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_mem_spanIn_image_mul {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ spanIn R T) (c : K) :
    x * c ∈ spanIn R ((fun t => t * c) '' T) := by
  have hx' : x ∈ Submodule.span R T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [zero_mul]; exact (Submodule.span R _).zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact (Submodule.span R _).add_mem hx hy
  | smul a y _ hy =>
    have e : a • y * c = a • (y * c) := by
      show (a : K) * y * c = (a : K) * (y * c)
      ring
    rw [e]
    exact (Submodule.span R _).smul_mem _ hy

theorem mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ spanIn R T :=
  Submodule.subset_span hx

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {T : Set K} :
    spanIn R T ⊆ spanIn S T := by
  rw [← spanIn_spanIn_of_le h T]
  exact Submodule.subset_span
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem map_mem_spanIn_monomialIdealSum {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {i₁ : A₀.K →ₐ[k] A₁.K} (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A₀.K)
    {RX : Subalgebra k A₀.K} {Rc : Subalgebra k Ac.K} {R₁ R : Subalgebra k A₁.K} (hR₁R : R₁ ≤ R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R)
    (hpc : ∀ d, pullbackIdeal ic A₀.space (J d) Rc = spanIn Rc (ic '' J d RX))
    (hp1 : ∀ d, pullbackIdeal i₁ A₀.space (J d) R₁ = spanIn R₁ (i₁ '' J d RX)) :
    ∀ x ∈ monomialIdealSum A₀ Ac ic μ S J Rc, κ x ∈ spanIn R (monomialIdealSum A₀ A₁ i₁ u S J R₁) := by
  intro x hx
  have h1 := map_mem_spanIn_image κ hRcR x hx
  refine spanIn_subset_spanIn_of_subset_spanIn ?_ h1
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
  refine spanIn_subset_spanIn_of_subset_spanIn ?_ h3
  rintro _ ⟨_, ⟨_, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩
  refine spanIn_subset_spanIn_of_le hR₁R (mem_spanIn_of_mem ?_)
  show _ ∈ spanIn R₁ _
  refine mem_spanIn_of_mem ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨d, hd, i₁ g', ?_, by rw [hκ1]⟩
  rw [hp1 d]
  exact mem_spanIn_of_mem ⟨g', hg', rfl⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
