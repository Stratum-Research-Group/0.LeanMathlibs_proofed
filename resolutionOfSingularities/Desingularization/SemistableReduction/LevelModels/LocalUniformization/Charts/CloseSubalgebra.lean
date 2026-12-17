import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [CommRing k] {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

def closeSubalgebra {A : Type*} [CommRing A] [Algebra k A] (φ ψ : A →ₐ[k] F)
    (hk : ∀ c : k, v (algebraMap k F c) ≤ 1) (ε : ℝ≥0) : Subalgebra k A where
  carrier := {a | v (φ a) ≤ 1 ∧ v (ψ a) ≤ 1 ∧ v (φ a - ψ a) ≤ ε}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' ha1 hb1,
      by rw [map_mul, map_mul]; exact mul_le_one' ha2 hb2, ?_⟩
    have e : φ (a * b) - ψ (a * b) = (φ a - ψ a) * φ b + ψ a * (φ b - ψ b) := by
      simp only [map_mul]; ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ ε * 1 := mul_le_mul' ha3 hb1
        _ = ε := mul_one _
    · calc _ ≤ 1 * ε := mul_le_mul' ha2 hb3
        _ = ε := one_mul _
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨by rw [map_add]; exact (v.map_add _ _).trans (max_le ha1 hb1),
      by rw [map_add]; exact (v.map_add _ _).trans (max_le ha2 hb2), ?_⟩
    have e : φ (a + b) - ψ (a + b) = (φ a - ψ a) + (φ b - ψ b) := by simp only [map_add]; ring
    rw [e]; exact (v.map_add _ _).trans (max_le ha3 hb3)
  algebraMap_mem' c := by
    refine ⟨by rw [AlgHom.commutes]; exact hk c, by rw [AlgHom.commutes]; exact hk c, ?_⟩
    simp

def strictCloseSubalgebra {A : Type*} [CommRing A] [Algebra k A] (φ ψ : A →ₐ[k] F)
    (hk : ∀ c : k, v (algebraMap k F c) ≤ 1) (ε : ℝ≥0) (hε : 0 < ε) : Subalgebra k A where
  carrier := {a | v (φ a) ≤ 1 ∧ v (ψ a) ≤ 1 ∧ v (φ a - ψ a) < ε}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' ha1 hb1,
      by rw [map_mul, map_mul]; exact mul_le_one' ha2 hb2, ?_⟩
    have e : φ (a * b) - ψ (a * b) = (φ a - ψ a) * φ b + ψ a * (φ b - ψ b) := by
      simp only [map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ v (φ a - ψ a) * 1 := mul_le_mul' le_rfl hb1
        _ < ε := by rw [mul_one]; exact ha3
    · calc _ ≤ 1 * v (φ b - ψ b) := mul_le_mul' ha2 le_rfl
        _ < ε := by rw [one_mul]; exact hb3
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨by rw [map_add]; exact (v.map_add _ _).trans (max_le ha1 hb1),
      by rw [map_add]; exact (v.map_add _ _).trans (max_le ha2 hb2), ?_⟩
    have e : φ (a + b) - ψ (a + b) = (φ a - ψ a) + (φ b - ψ b) := by simp only [map_add]; ring
    rw [e]; exact lt_of_le_of_lt (v.map_add _ _) (max_lt ha3 hb3)
  algebraMap_mem' c := by
    refine ⟨by rw [AlgHom.commutes]; exact hk c, by rw [AlgHom.commutes]; exact hk c, ?_⟩
    simpa using hε

theorem valuation_sub_le_of_mem_adjoin {A : Type*} [CommRing A] [Algebra k A] (φ ψ : A →ₐ[k] F)
    (hk : ∀ c : k, v (algebraMap k F c) ≤ 1) (ε : ℝ≥0) (s : Set A)
    (hs : ∀ a ∈ s, v (φ a) ≤ 1 ∧ v (ψ a) ≤ 1 ∧ v (φ a - ψ a) ≤ ε) :
    ∀ a ∈ Algebra.adjoin k s, v (φ a) ≤ 1 ∧ v (ψ a) ≤ 1 ∧ v (φ a - ψ a) ≤ ε :=
  fun _ ha => (Algebra.adjoin_le (S := closeSubalgebra v φ ψ hk ε) hs) ha

theorem valuation_sub_lt_of_mem_adjoin {A : Type*} [CommRing A] [Algebra k A] (φ ψ : A →ₐ[k] F)
    (hk : ∀ c : k, v (algebraMap k F c) ≤ 1) (ε : ℝ≥0) (hε : 0 < ε) (s : Set A)
    (hs : ∀ a ∈ s, v (φ a) ≤ 1 ∧ v (ψ a) ≤ 1 ∧ v (φ a - ψ a) < ε) :
    ∀ a ∈ Algebra.adjoin k s, v (φ a) ≤ 1 ∧ v (ψ a) ≤ 1 ∧ v (φ a - ψ a) < ε :=
  fun _ ha => (Algebra.adjoin_le (S := strictCloseSubalgebra v φ ψ hk ε hε) hs) ha

theorem valuation_eval_map_sub_le {A : Type*} [CommRing A] (G : A[X]) (φ ψ : A →+* F) (ε : ℝ≥0)
    (hG : ∀ i, v (φ (G.coeff i) - ψ (G.coeff i)) ≤ ε) {y : F} (hy : v y ≤ 1) :
    v ((G.map φ).eval y - (G.map ψ).eval y) ≤ ε := by
  rw [eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun i _ => ?_
  rw [← sub_mul, map_mul, map_pow]
  calc _ ≤ ε * 1 := mul_le_mul' (hG i) (pow_le_one' hy _)
    _ = ε := mul_one _

theorem valuation_eval_map_sub_lt {A : Type*} [CommRing A] (G : A[X]) (φ ψ : A →+* F) (ε : ℝ≥0) (hε : 0 < ε)
    (hG : ∀ i, v (φ (G.coeff i) - ψ (G.coeff i)) < ε) {y : F} (hy : v y ≤ 1) :
    v ((G.map φ).eval y - (G.map ψ).eval y) < ε := by
  rw [eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt hε.ne' fun i _ => ?_
  rw [← sub_mul, map_mul, map_pow]
  calc _ ≤ v (φ (G.coeff i) - ψ (G.coeff i)) * 1 := mul_le_mul' le_rfl (pow_le_one' hy _)
    _ < ε := by rw [mul_one]; exact hG i

theorem valuation_eval_sub_eq {p : F[X]} (hp : ∀ i, v (p.coeff i) ≤ 1) {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hd : v ((derivative p).eval b) = 1) (hab : v (a - b) < 1) :
    v (p.eval a - p.eval b) = v (a - b) := by
  obtain ⟨q, hq, e⟩ := NewtonIteration.exists_eval_eq_add_derivative_add_sq_mul (S := v.integer) (P := p) (a := a) (b := b)
    (fun i => (Valuation.mem_integer_iff _ _).2 (hp i)) ((Valuation.mem_integer_iff _ _).2 ha)
    ((Valuation.mem_integer_iff _ _).2 hb)
  have hq' : v q ≤ 1 := (Valuation.mem_integer_iff _ _).1 hq
  have e2 : p.eval a - p.eval b = (a - b) * ((derivative p).eval b + (a - b) * q) := by
    rw [e]; ring
  have h3 : v ((a - b) * q) < v ((derivative p).eval b) := by
    rw [hd, map_mul]
    calc _ ≤ v (a - b) * 1 := mul_le_mul' le_rfl hq'
      _ < 1 := by rw [mul_one]; exact hab
  rw [e2, map_mul, v.map_add_eq_of_lt_left h3, hd, mul_one]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints
