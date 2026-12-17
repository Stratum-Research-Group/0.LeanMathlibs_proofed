import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MinQuotientAdmissibleIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TubeNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogBlowupInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryMonomialGeneration

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (T : Set K) : spanIn R (spanIn R T) = spanIn R T := by
  unfold spanIn; rw [Submodule.span_eq]

theorem idealAdd_eq_spanIn_union {I J : IdealSheaf k K} {R : Subalgebra k K} {T₁ T₂ : Set K} (h1 : I R = spanIn R T₁)
    (h2 : J R = spanIn R T₂) : idealAdd I J R = spanIn R (T₁ ∪ T₂) := by
  unfold idealAdd spanIn
  rw [h1, h2]
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem idealMul_eq_spanIn_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {T₁ T₂ : Set K} (h1 : I R = spanIn R T₁)
    (h2 : J R = spanIn R T₂) : idealMul I J R = spanIn R (T₁ * T₂) := by
  have e : {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} = (I R) * (J R) := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  unfold idealMul
  rw [e, h1, h2]
  unfold spanIn
  rw [← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq, Submodule.span_mul_span]

theorem idealPow_eq_spanIn_pow {I : IdealSheaf k K} {R : Subalgebra k K} {T : Set K} (h : I R = spanIn R T) (n : ℕ) :
    idealPow I n R = spanIn R (T ^ n) := by
  unfold idealPow
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {x y : K} (hx : x ∈ boundaryMonoid π R) (hy : y ∈ boundaryMonoid π R) :
    x * y ∈ boundaryMonoid π R := by
  obtain ⟨hxR, hx0, hxr⟩ := hx
  obtain ⟨hyR, hy0, hyr⟩ := hy
  refine ⟨mul_mem hxR hyR, mul_ne_zero hx0 hy0, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hxr hf
  obtain ⟨-, b, hb⟩ := hyr hf
  refine ⟨hfR, a + b, ?_⟩
  unfold spanIn at ha hb ⊢
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at ha hb ⊢
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨s * t, ?_⟩
  rw [pow_add, ← hs, ← ht]
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
  ring

theorem one_mem_boundaryMonoid_of_mem {π : IdealSheaf k K} {R : Subalgebra k K} {x : K} (hx : x ∈ boundaryMonoid π R) : (1 : K) ∈ boundaryMonoid π R := by
  refine ⟨one_mem R, one_ne_zero, fun f hf => ?_⟩
  have hfR : f ∈ R := (hx.2.2 hf).1
  refine ⟨hfR, 1, ?_⟩
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨f, hfR⟩, by simp [Subalgebra.smul_def]⟩

theorem pow_subset_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {T : Set K} (h1 : (1 : K) ∈ boundaryMonoid π R) (hT : T ⊆ boundaryMonoid π R) :
    ∀ n : ℕ, T ^ n ⊆ boundaryMonoid π R
  | 0 => by intro x hx; rw [pow_zero, Set.mem_one] at hx; rw [hx]; exact h1
  | n + 1 => by
    intro x hx
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact mul_mem_boundaryMonoid (pow_subset_boundaryMonoid h1 hT n ha) (hT hb)

theorem mul_subset_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {T₁ T₂ : Set K} (h1 : T₁ ⊆ boundaryMonoid π R) (h2 : T₂ ⊆ boundaryMonoid π R) :
    T₁ * T₂ ⊆ boundaryMonoid π R := by
  intro x hx
  rw [Set.mem_mul] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact mul_mem_boundaryMonoid (h1 ha) (h2 hb)

def IsGeneratedByBoundaryMonomials (π : IdealSheaf k K) (R₀ S : Subalgebra k K) (J : IdealSheaf k K) : Prop :=
  ∃ T : Set K, T ⊆ boundaryMonoid π S ∧ J R₀ = spanIn R₀ T

theorem isGeneratedByBoundaryMonomials_idealAdd {π : IdealSheaf k K} {R₀ S : Subalgebra k K} {I J : IdealSheaf k K} (h1 : IsGeneratedByBoundaryMonomials π R₀ S I) (h2 : IsGeneratedByBoundaryMonomials π R₀ S J) :
    IsGeneratedByBoundaryMonomials π R₀ S (idealAdd I J) := by
  obtain ⟨T₁, hT₁, e₁⟩ := h1
  obtain ⟨T₂, hT₂, e₂⟩ := h2
  exact ⟨T₁ ∪ T₂, Set.union_subset hT₁ hT₂, idealAdd_eq_spanIn_union e₁ e₂⟩

theorem isGeneratedByBoundaryMonomials_idealMul {π : IdealSheaf k K} {R₀ S : Subalgebra k K} {I J : IdealSheaf k K} (h1 : IsGeneratedByBoundaryMonomials π R₀ S I) (h2 : IsGeneratedByBoundaryMonomials π R₀ S J) :
    IsGeneratedByBoundaryMonomials π R₀ S (idealMul I J) := by
  obtain ⟨T₁, hT₁, e₁⟩ := h1
  obtain ⟨T₂, hT₂, e₂⟩ := h2
  exact ⟨T₁ * T₂, mul_subset_boundaryMonoid hT₁ hT₂, idealMul_eq_spanIn_mul e₁ e₂⟩

theorem isGeneratedByBoundaryMonomials_idealPow {π : IdealSheaf k K} {R₀ S : Subalgebra k K} {I : IdealSheaf k K} (h1 : (1 : K) ∈ boundaryMonoid π S) (h : IsGeneratedByBoundaryMonomials π R₀ S I)
    (n : ℕ) : IsGeneratedByBoundaryMonomials π R₀ S (idealPow I n) := by
  obtain ⟨T, hT, e⟩ := h
  exact ⟨T ^ n, pow_subset_boundaryMonoid h1 hT n, idealPow_eq_spanIn_pow e n⟩

theorem isMonomialIdealAt_of_eq_spanIn {π J : IdealSheaf k K} {S : Subalgebra k K} {T : Set K} (hT : T ⊆ boundaryMonoid π S) (e : J S = spanIn S T) :
    IsMonomialIdealAt π J S := by
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · rw [e]
    intro x hx
    have hsub : T ⊆ spanIn S T ∩ boundaryMonoid π S := fun y hy => ⟨Submodule.subset_span hy, hT hy⟩
    exact (Submodule.span_mono (R := S) hsub) hx
  · have : spanIn S (J S ∩ boundaryMonoid π S) ⊆ spanIn S (J S) := Submodule.span_mono (R := S) Set.inter_subset_left
    rw [e] at this ⊢
    rw [spanIn_spanIn] at this
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryMonomialGeneration
