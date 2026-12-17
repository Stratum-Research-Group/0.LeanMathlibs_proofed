import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def spanProductSet (R : Subalgebra vk.integer K) (T₁ T₂ : Set K) : Set K :=
  {x | ∃ y ∈ span R T₁, ∃ z ∈ span R T₂, x = y * z}

lemma span_span_spanProductSet {R S : Subalgebra vk.integer K} (hRS : R ≤ S) (T₁ T₂ : Set K) :
    span S (span R (spanProductSet R T₁ T₂)) =
      ((Submodule.span S T₁ * Submodule.span S T₂ : Submodule S K) : Set K) := by
  rw [span_span_of_le hRS, Submodule.span_mul_span]
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [← Submodule.span_mul_span]
    exact Submodule.mul_mem_mul (span_subset_span_of_le hRS subset_span hy) (span_subset_span_of_le hRS subset_span hz)
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    exact Submodule.subset_span ⟨y, subset_span hy, z, subset_span hz, rfl⟩

lemma span_singleton_mul_span_singleton {S : Subalgebra vk.integer K} (g f : K) :
    (Submodule.span S {g} * Submodule.span S {f} : Submodule S K) = Submodule.span S {g * f} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

lemma span_eq_span_iff {S : Subalgebra vk.integer K} {T T' : Set K} :
    span S T = span S T' ↔ Submodule.span S T = Submodule.span S T' := by
  unfold span
  exact SetLike.coe_set_eq

lemma le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma le_normalization (C : Subalgebra vk.integer K) : C ≤ GlobalPrincipalization.normalization C := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

lemma mem_of_mem_spec_normalization_adjoin {T : Set K} {R : Subalgebra vk.integer K} (h : R ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer T)))
    {x : K} (hx : x ∈ T) : x ∈ R :=
  le_of_mem_spec h (le_normalization _ (Algebra.subset_adjoin hx))

lemma apply_mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} : i x ∈ R.map (i.restrictScalars vk.integer) ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← i.toRingHom.injective he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, apply_mem_map_iff, apply_mem_map_iff, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => id (h.1 ((apply_mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ nonunitsIn R' := h.2 ⟨(apply_mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma map_div_pow_mem_of_mem_pow (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hle : R.map (i.restrictScalars vk.integer) ≤ R')
    {P : Submodule R K} {μ : K'} (hP : ∀ p ∈ P, i p / μ ∈ R') :
    ∀ m : ℕ, ∀ x ∈ P ^ m, i x / μ ^ m ∈ R' := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [pow_zero, div_one]
    exact hle ((apply_mem_map_iff i).mpr y.2)
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [map_mul, pow_succ, ← div_mul_div_comm]
      exact R'.mul_mem (ih y hy) (hP z hz)
    · intro y z hy hz
      rw [map_add, add_div]
      exact R'.add_mem hy hz

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
