import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
open scoped Pointwise
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_iff {R : Subalgebra k K} {S : Set K} {x : K} : x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  rw [mem_spanIn_iff] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : r • x = (⟨(r : K), h r.2⟩ : R') • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  rw [mem_spanIn_iff] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => exact R.mul_mem r.2 hx

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R' (spanIn R S) = spanIn R' S := by
  apply le_antisymm (α := Set K)
  · intro x hx
    rw [mem_spanIn_iff] at hx ⊢
    have : Submodule.span R' (spanIn R S) ≤ Submodule.span R' S :=
      Submodule.span_le.2 (spanIn_subset_spanIn_of_le h)
    exact this hx
  · exact Submodule.span_mono (Submodule.subset_span)

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m x : K} (hm : m ∈ R) (hx : x ∈ R) :
    x ∈ radicalIn R {m} ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    rw [mem_spanIn_iff, Submodule.mem_span_singleton] at hn
    obtain ⟨r, hr⟩ := hn
    rw [Ideal.mem_span_singleton']
    exact ⟨r, Subtype.ext (by simpa [Algebra.smul_def] using hr)⟩
  · rintro ⟨n, hn⟩
    refine ⟨hx, n, ?_⟩
    rw [Ideal.mem_span_singleton'] at hn
    obtain ⟨r, hr⟩ := hn
    rw [mem_spanIn_iff, Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    have := congrArg Subtype.val hr
    simpa [Algebra.smul_def] using this

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  rw [mem_spanIn_iff] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add x y _ _ hx hy =>
    have hxR := hx.1
    have hyR := hy.1
    rw [mem_radicalIn_singleton_iff hm (R.add_mem hxR hyR)]
    have h1 := (mem_radicalIn_singleton_iff hm hxR).1 hx
    have h2 := (mem_radicalIn_singleton_iff hm hyR).1 hy
    exact Ideal.add_mem _ h1 h2
  | smul r x _ hx =>
    have hxR := hx.1
    have hrx : r • x = (r : K) * x := rfl
    rw [hrx, mem_radicalIn_singleton_iff hm (R.mul_mem r.2 hxR)]
    have h1 := (mem_radicalIn_singleton_iff hm hxR).1 hx
    exact Ideal.mul_mem_left _ r h1

theorem dominates_trans {R₀ R₁ R₂ : Subalgebra k K} (h1 : Dominates R₂ R₁) (h0 : Dominates R₁ R₀) : Dominates R₂ R₀ :=
  ⟨le_trans h0.1 h1.1, fun _ hx => h1.2 (h0.2 hx)⟩

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m n : K} (hm : m ∈ boundaryMonoid π R) (hn : n ∈ boundaryMonoid π R) :
    m * n ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem hm.1 hn.1, mul_ne_zero hm.2.1 hn.2.1, fun g hg => ⟨(hm.2.2 hg).1, ?_⟩⟩
  obtain ⟨-, a, ha⟩ := hm.2.2 hg
  obtain ⟨-, b, hb⟩ := hn.2.2 hg
  refine ⟨a + b, ?_⟩
  rw [mem_spanIn_iff, Submodule.mem_span_singleton] at ha hb ⊢
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  refine ⟨r * s, ?_⟩
  rw [pow_add, ← hr, ← hs]
  simp only [Algebra.smul_def, map_mul]
  ring

theorem one_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R :=
  ⟨R.one_mem, one_ne_zero, fun g hg => ⟨h hg, 0, by simp only [pow_zero]; exact Submodule.subset_span rfl⟩⟩

theorem pow_subset_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) {M : Set K} (hM : M ⊆ boundaryMonoid π R) :
    ∀ d : ℕ, M ^ d ⊆ boundaryMonoid π R := by
  intro d
  induction d with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    rw [hx]
    exact one_mem_boundaryMonoid h
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
    exact mul_mem_boundaryMonoid (ih ha) (hM hb)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward
