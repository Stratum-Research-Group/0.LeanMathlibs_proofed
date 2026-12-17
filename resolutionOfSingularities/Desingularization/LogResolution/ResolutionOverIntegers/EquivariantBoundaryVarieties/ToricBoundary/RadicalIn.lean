import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem spanIn_mono_subalgebra {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : spanIn R S ⊆ spanIn ξ S := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [this]; exact Submodule.smul_mem _ _ ha

theorem add_mem_radicalIn {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ radicalIn R {m}) : (r : K) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 ha
  refine mem_spanIn_singleton_iff.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]; push_cast; ring

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn r ha

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; simp

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => exact R.mul_mem r.2 ha

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {m f : K} {n : ℕ} (hf : f ∈ R) (h : f ^ n ∈ radicalIn R {m}) : f ∈ radicalIn R {m} := by
  obtain ⟨-, l, hl⟩ := h
  exact ⟨hf, n * l, by rw [pow_mul]; exact hl⟩

theorem radicalIn_spanIn_eq_of_pow_mem {R : Subalgebra k K} {S₀ : Set K} {g : K} (hS : S₀ ⊆ R) (hg : g ∈ R)
    (h1 : ∀ s ∈ S₀, ∃ n : ℕ, s ^ n ∈ spanIn R {g}) (h2 : ∃ n : ℕ, g ^ n ∈ spanIn R S₀) :
    radicalIn R (spanIn R S₀) = radicalIn R {g} := by
  apply Set.Subset.antisymm
  · rintro f ⟨hf, n, hn⟩
    rw [spanIn_spanIn] at hn
    have : spanIn R S₀ ⊆ radicalIn R {g} := spanIn_subset_radicalIn hg fun s hs => by
      obtain ⟨m, hm⟩ := h1 s hs
      exact mem_radicalIn_of_pow_mem (hS hs) ⟨pow_mem (hS hs) m, 1, by rw [pow_one]; exact hm⟩
    exact mem_radicalIn_of_pow_mem hf (this hn)
  · rintro f ⟨hf, n, hn⟩
    obtain ⟨m, hm⟩ := h2
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
    refine ⟨hf, n * m, ?_⟩
    rw [spanIn_spanIn, pow_mul, ← hr, mul_pow]
    have : spanIn R S₀ = (Submodule.span R S₀ : Set K) := rfl
    rw [this]
    have := Submodule.smul_mem (Submodule.span R S₀) (r ^ m) (show g ^ m ∈ Submodule.span R S₀ from hm)
    simpa [Algebra.smul_def] using this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
