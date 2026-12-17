import Desingularization.FunctorialResolution.NormalizedBlowupCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

section

variable {A : Type u} [CommRing A]

lemma span_range_prod_eq_pow {ι : Type*} (g : ι → A) (N : ℕ) :
    Ideal.span (Set.range (fun α : Fin N → ι => ∏ k, g (α k))) = Ideal.span (Set.range g) ^ N := by
  induction N with
  | zero =>
    have h : Set.range (fun α : Fin 0 → ι => ∏ k, g (α k)) = {1} := by
      ext x
      simp only [Set.mem_range, Finset.univ_eq_empty, Finset.prod_empty, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨Fin.elim0, hx.symm⟩⟩
    rw [h, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_one]
  | succ N ih =>
    open scoped Pointwise in
    have h : Set.range (fun α : Fin (N + 1) → ι => ∏ k, g (α k)) =
        Set.range g * Set.range (fun α : Fin N → ι => ∏ k, g (α k)) := by
      ext x
      constructor
      · rintro ⟨α, rfl⟩
        exact ⟨g (α 0), ⟨α 0, rfl⟩, _, ⟨fun k => α k.succ, rfl⟩, (Fin.prod_univ_succ (fun k => g (α k))).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
        exact ⟨Fin.cons i β, by simp [Fin.prod_univ_succ]⟩
    rw [h, ← Ideal.span_mul_span', ih, pow_succ']

def productGenerator {N M r t : ℕ} (a : Fin r → A) (s : Fin t → A) (q : (Fin N → Fin r) × (Fin M → Fin t)) : A :=
  (∏ k, a (q.1 k)) * ∏ k, s (q.2 k)

lemma span_range_productGenerator {N M r t : ℕ} (a : Fin r → A) (s : Fin t → A) :
    Ideal.span (Set.range (productGenerator a s : (Fin N → Fin r) × (Fin M → Fin t) → A)) =
      Ideal.span (Set.range a) ^ N * Ideal.span (Set.range s) ^ M := by
  open scoped Pointwise in
  have h : Set.range (productGenerator a s : (Fin N → Fin r) × (Fin M → Fin t) → A) =
      Set.range (fun α : Fin N → Fin r => ∏ k, a (α k)) *
        Set.range (fun β : Fin M → Fin t => ∏ k, s (β k)) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨q.1, rfl⟩, _, ⟨q.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
      exact ⟨(α, β), rfl⟩
  rw [h, ← Ideal.span_mul_span', span_range_prod_eq_pow, span_range_prod_eq_pow]

lemma productGenerator_mem_nonZeroDivisors {N M r t : ℕ} (a : Fin r → A) (s : Fin t → A) (han : ∀ k, a k ∈ nonZeroDivisors A)
    (hsn : ∀ k, s k ∈ nonZeroDivisors A) (q : (Fin N → Fin r) × (Fin M → Fin t)) :
    productGenerator a s q ∈ nonZeroDivisors A := by
  unfold productGenerator
  exact mul_mem (prod_mem fun k _ => han _) (prod_mem fun k _ => hsn _)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def denominatorIdeal (R : Subalgebra A K) (w : K) : Ideal A where
  carrier := {x | ∃ y ∈ R, y * w = algebraMap A K x}
  add_mem' {x x'} hx hx' := by
    obtain ⟨y, hy, h⟩ := hx
    obtain ⟨y', hy', h'⟩ := hx'
    exact ⟨y + y', R.add_mem hy hy', by rw [add_mul, h, h', map_add]⟩
  zero_mem' := ⟨0, R.zero_mem, by simp⟩
  smul_mem' c {x} hx := by
    obtain ⟨y, hy, h⟩ := hx
    exact ⟨algebraMap A K c * y, R.mul_mem (R.algebraMap_mem c) hy, by rw [mul_assoc, h, smul_eq_mul, map_mul]⟩

lemma mem_denominatorIdeal {R : Subalgebra A K} {w : K} {x : A} :
    x ∈ denominatorIdeal R w ↔ ∃ y ∈ R, y * w = algebraMap A K x := by
  exact Iff.rfl

lemma mem_blowupChart_of_mem_adjoin {mc : ℕ} (cc : Fin mc → A) (i : Fin mc) {x : K}
    (hx : x ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse (algebraMap A K (cc i))) '' Set.range (algebraMap A K ∘ cc))) :
    x ∈ blowupChart K cc i := by
  exact le_relIntegralClosure _ hx

lemma ratio_mem_blowupChart {mc : ℕ} (cc : Fin mc → A) (i j : Fin mc) :
    algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i)) ∈ blowupChart K cc i := by
  exact mem_blowupChart_of_mem_adjoin cc i
    (Algebra.subset_adjoin (Or.inr ⟨(algebraMap A K ∘ cc) j, ⟨j, rfl⟩, rfl⟩))

end

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
