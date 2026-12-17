import Desingularization.LogResolution.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u

namespace MonomialForms
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (f : K) : f ∈ Desingularization.LogRegularModels.spanIn R {f} :=
  Submodule.subset_span rfl

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem mem_of_mem_spanIn {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) {f : K} (hf : f ∈ Desingularization.LogRegularModels.spanIn R S) :
    f ∈ R := by
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

def idealOfSpanSingleton (R : Subalgebra k K) (m : K) : Ideal R := (Submodule.span R {m}).comap (Algebra.linearMap R K)

theorem mem_idealOfSpanSingleton_iff {R : Subalgebra k K} {m : K} (x : R) : x ∈ idealOfSpanSingleton R m ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R {m} := Iff.rfl

theorem mem_radical_singleton_iff {R : Subalgebra k K} {m f : K} : f ∈ Desingularization.LogRegularModels.radical R {m} ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (idealOfSpanSingleton R m).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_idealOfSpanSingleton_iff]; simpa using hn⟩
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_idealOfSpanSingleton_iff] at hn; simpa using hn⟩

theorem spanIn_radical_singleton_subset (R : Subalgebra k K) (m : K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical R {m}) ⊆ Desingularization.LogRegularModels.radical R {m} := by
  intro f hf
  change f ∈ Submodule.span R (Desingularization.LogRegularModels.radical R {m}) at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact mem_radical_singleton_iff.2 ⟨R.zero_mem, by
      have : ((⟨0, R.zero_mem⟩ : R)) = 0 := rfl
      rw [this]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
      obtain ⟨hx', hx''⟩ := mem_radical_singleton_iff.1 hx
      obtain ⟨hy', hy''⟩ := mem_radical_singleton_iff.1 hy
      exact mem_radical_singleton_iff.2 ⟨R.add_mem hx' hy', by
        have : (⟨x + y, R.add_mem hx' hy'⟩ : R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [this]; exact Ideal.add_mem _ hx'' hy''⟩
  | smul a x _ hx =>
      obtain ⟨hx', hx''⟩ := mem_radical_singleton_iff.1 hx
      have hm : a • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx'
      exact mem_radical_singleton_iff.2 ⟨hm, by
        have : (⟨a • x, hm⟩ : R) = a * ⟨x, hx'⟩ := by ext; simp [Subalgebra.smul_def]
        rw [this]; exact Ideal.mul_mem_left _ _ hx''⟩

theorem laurentMonomial_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1

end MonomialForms
end Desingularization.LogResolution.BirationalAlgebra.LogCharts
