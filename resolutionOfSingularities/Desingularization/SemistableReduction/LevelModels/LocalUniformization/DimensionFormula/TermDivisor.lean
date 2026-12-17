import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

def TermDivisorIsUnitMulTerm {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K)
  (A : Subalgebra vk.integer K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
  (W : Fin d → K) (a₀ : k × (Fin r → ℤ)), IsLogChart π A e Q y W a₀ → ∀ R ∈ spec A,
  (∀ q ∈ Q, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ Q → ¬ IsUnitIn R (monomialTerm e q)) → ∀ m ∈ R, m ≠ 0 → ∀ b ∈ Q, b.1 ≠ 0 → monomialTerm e b ∈ span R {m} →
  ∃ q ∈ Q, q.1 ≠ 0 ∧ IsUnitIn R (m / monomialTerm e q)

namespace MonomialRadicals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem mem_span_singleton_self (R : Subalgebra vk.integer K) (f : K) : f ∈ span R {f} :=
  Submodule.subset_span rfl

theorem span_span (R : Subalgebra vk.integer K) (S : Set K) : span R (span R S) = span R S := by
  unfold span; rw [Submodule.span_eq]

theorem mem_of_mem_span {R : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ R) {f : K} (hf : f ∈ span R S) :
    f ∈ R := by
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

def idealSpanSingleton (R : Subalgebra vk.integer K) (m : K) : Ideal R := (Submodule.span R {m}).comap (Algebra.linearMap R K)

theorem mem_idealSpanSingleton_iff {R : Subalgebra vk.integer K} {m : K} (x : R) : x ∈ idealSpanSingleton R m ↔ (x : K) ∈ span R {m} := Iff.rfl

theorem mem_radical_singleton_iff {R : Subalgebra vk.integer K} {m f : K} : f ∈ radical R {m} ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (idealSpanSingleton R m).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_idealSpanSingleton_iff]; simpa using hn⟩
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_idealSpanSingleton_iff] at hn; simpa using hn⟩

theorem span_radical_singleton_subset (R : Subalgebra vk.integer K) (m : K) : span R (radical R {m}) ⊆ radical R {m} := by
  intro f hf
  change f ∈ Submodule.span R (radical R {m}) at hf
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

theorem monomialTerm_mem_nonunitsIn {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid)
    (h0 : q.1 ≠ 0) (hinv : (q.1⁻¹, -q.2) ∉ C.monoid) : monomialTerm C.e q ∈ nonunitsIn R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨q, hq, h0, hinv, rfl⟩)

theorem monomialTerm_mem {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid) :
    monomialTerm C.e q ∈ R := by
  by_cases h0 : q.1 = 0
  · simp [monomialTerm, h0]
  by_cases hinv : (q.1⁻¹, -q.2) ∈ C.monoid
  · have h2 : q.2 = 0 := C.sharp q hq h0 hinv
    have ht : monomialTerm C.e q = algebraMap k K q.1 := by simp [monomialTerm, h2]
    rw [ht]
    rcases Nat.eq_zero_or_pos C.m with hm | hm
    · exact (C.hor hm).2 q.1
    · have h1 : vk q.1 ≤ 1 := by simpa [h2] using hq ⟨0, hm⟩
      exact R.algebraMap_mem (⟨q.1, h1⟩ : vk.integer)
  · exact (monomialTerm_mem_nonunitsIn C hq h0 hinv).1

end MonomialRadicals
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
