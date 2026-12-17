import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ValuationSpanBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_mem_span_image_mul {R : Subalgebra vk.integer K} {T : Set K} {x : K} (hx : x ∈ span R T) (c : K) :
    x * c ∈ span R ((fun t => t * c) '' T) := by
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

theorem mem_span_of_mem {R : Subalgebra vk.integer K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ span R T :=
  Submodule.subset_span hx

theorem span_subset_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {T : Set K} : span R T ⊆ span S T := by
  rw [← span_span_of_le h T]
  exact Submodule.subset_span
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem map_mem_span_monomialIdealSum {A₀ Ac A₁ : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {i₁ : A₀.K →ₐ[k] A₁.K} (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf vk A₀.K)
    {RX : Subalgebra vk.integer A₀.K} {Rc : Subalgebra vk.integer Ac.K} {R₁ R : Subalgebra vk.integer A₁.K} (hR₁R : R₁ ≤ R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R)
    (hpc : ∀ d, pullbackIdeal ic A₀.variety (J d) Rc = span Rc (ic '' J d RX))
    (hp1 : ∀ d, pullbackIdeal i₁ A₀.variety (J d) R₁ = span R₁ (i₁ '' J d RX)) :
    ∀ x ∈ monomialIdealSum A₀ Ac ic μ S J Rc, κ x ∈ span R (monomialIdealSum A₀ A₁ i₁ u S J R₁) := by
  intro x hx
  have h1 := map_mem_span_image κ hRcR x hx
  refine span_subset_span_of_subset_span ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
  obtain ⟨d, hd, g, hg, rfl⟩ := hy
  rw [hpc d] at hg
  have h2 := map_mem_span_image κ hRcR g hg
  have e : κ (g * ∏ b, μ b ^ d b) = κ g * ∏ b, u b ^ d b := by
    rw [map_mul, map_prod]
    simp [map_pow, hκ2]
  rw [e]
  have h3 := mul_mem_span_image_mul h2 (∏ b, u b ^ d b)
  refine span_subset_span_of_subset_span ?_ h3
  rintro _ ⟨_, ⟨_, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩
  refine span_subset_span_of_le hR₁R (mem_span_of_mem ?_)
  show _ ∈ span R₁ _
  refine mem_span_of_mem ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨d, hd, i₁ g', ?_, by rw [hκ1]⟩
  rw [hp1 d]
  exact mem_span_of_mem ⟨g', hg', rfl⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
