import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.Domination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def cubeChartGenerators (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) (v : ι → K') (N : ι → ℕ) : Set K' :=
  (R.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' idealPow π (N a) R

def cubeChart (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) (v : ι → K') (N : ι → ℕ) : Subalgebra vk.integer K' :=
  GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (cubeChartGenerators i R π v N))

theorem mem_cubeModelSpace_iff {i : K →ₐ[k] K'} {V : ModelSpace vk K} {π : IdealSheaf vk K} {v : ι → K'} {N : ι → ℕ} {R' : Subalgebra vk.integer K'} :
    R' ∈ cubeModelSpace i V π v N ↔ ∃ R ∈ V, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ R' ∈ spec (cubeChart i R π v N) := Iff.rfl

variable {i : K →ₐ[k] K'} {R : Subalgebra vk.integer K} {π : IdealSheaf vk K} {v : ι → K'} {N : ι → ℕ}

theorem adjoin_cubeGenerators_le {T : Subalgebra vk.integer K'} (h1 : ∀ x ∈ R, i x ∈ T) (h2 : ∀ a, v a ∈ T)
    (h3 : ∀ a, ∀ f ∈ idealPow π (N a) R, i f / v a ∈ T) : Algebra.adjoin vk.integer (cubeChartGenerators i R π v N) ≤ T := by
  rw [Algebra.adjoin_le_iff]
  rintro y ((hy | ⟨a, rfl⟩) | hy)
  · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h1 x hx
  · exact h2 a
  · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hy
    exact h3 a f hf

theorem apply_mem_adjoin_cubeGenerators {x : K} (hx : x ∈ R) : i x ∈ Algebra.adjoin vk.integer (cubeChartGenerators i R π v N) :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))

theorem variable_mem_adjoin_cubeGenerators (a : ι) : v a ∈ Algebra.adjoin vk.integer (cubeChartGenerators i R π v N) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))

theorem div_variable_mem_adjoin_cubeGenerators (a : ι) {f : K} (hf : f ∈ idealPow π (N a) R) : i f / v a ∈ Algebra.adjoin vk.integer (cubeChartGenerators i R π v N) :=
  Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, f, hf, rfl⟩))

theorem adjoin_cubeGenerators_le_cubeCoordinateRing : Algebra.adjoin vk.integer (cubeChartGenerators i R π v N) ≤ cubeChart i R π v N := NormalizedBlowupProperties.le_normalization _

theorem idealPow_eq_span_singleton_pow {J : IdealSheaf vk K} {g : K} (hg : J R = span R {g}) (n : ℕ) : idealPow J n R = span R {g ^ n} := by
  unfold idealPow
  rw [hg]
  unfold span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem apply_mem_span_image {R' : Subalgebra vk.integer K'} (hR : ∀ r ∈ R, i r ∈ R') {S : Set K} {x : K}
    (hx : x ∈ span R S) : i x ∈ span R' (i '' S) := by
  unfold span at *
  rw [SetLike.mem_coe] at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul r y _ ih =>
    have := Submodule.smul_mem _ (⟨i r, hR r r.2⟩ : R') ih
    rw [Subalgebra.smul_def] at this ⊢
    simpa [map_mul] using this

theorem span_image_span_singleton {R' : Subalgebra vk.integer K'} (hR : ∀ r ∈ R, i r ∈ R') (g : K) :
    span R' (i '' span R {g}) = span R' {i g} := by
  apply Set.Subset.antisymm
  · unfold span
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := apply_mem_span_image (R' := R') hR hx
    rwa [Set.image_singleton] at this
  · unfold span
    rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    rintro _ rfl
    exact ⟨g, Submodule.subset_span rfl, rfl⟩

theorem isValuationSubalgebra_comap {O : Subalgebra vk.integer K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap (i.restrictScalars vk.integer)) := by
  intro x
  rcases hO (i x) with h1 | h1
  · exact Or.inl h1
  · right
    show i x⁻¹ ∈ O
    rw [map_inv₀]
    exact h1

theorem apply_mem_of_dominates_map {R' : Subalgebra vk.integer K'} (hd : Dominates R' (R.map (i.restrictScalars vk.integer))) : ∀ r ∈ R, i r ∈ R' :=
  fun r hr => hd.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
