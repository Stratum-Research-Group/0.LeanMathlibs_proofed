import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {T : Type*} [CommRing T]

def Closure (N : ℕ) (u y : T) (F : PowerSeries T) : Prop :=
  ∃ r, y = (PowerSeries.trunc N F).eval u + u ^ N * r

theorem eval_trunc (N : ℕ) (u : T) (F : PowerSeries T) :
    (PowerSeries.trunc N F).eval u = ∑ i ∈ Finset.range N, PowerSeries.coeff i F * u ^ i := by
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range]
  rfl

theorem zero_mem (u y : T) (F : PowerSeries T) : Closure 0 u y F := ⟨y, by simp⟩

theorem add_mem {N : ℕ} {u y z : T} {F G : PowerSeries T} (h1 : Closure N u y F) (h2 : Closure N u z G) :
    Closure N u (y + z) (F + G) := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨s, rfl⟩ := h2
  exact ⟨r + s, by rw [map_add, eval_add]; ring⟩

theorem trunc_mem (N : ℕ) (u : T) (F : PowerSeries T) : Closure N u ((PowerSeries.trunc N F).eval u) F :=
  ⟨0, by simp⟩

theorem polynomial_mem (N : ℕ) (u : T) (P : T[X]) : Closure N u (P.eval u) (P : PowerSeries T) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have := add_mem hp hq
    rwa [← eval_add, ← Polynomial.coe_add] at this
  | monomial n a =>
    rw [Polynomial.coe_monomial, Closure, eval_trunc]
    by_cases hn : n < N
    · refine ⟨0, ?_⟩
      simp only [PowerSeries.coeff_monomial, mul_zero, add_zero, eval_monomial]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 hn) h
    · refine ⟨a * u ^ (n - N), ?_⟩
      have hz : ∑ i ∈ Finset.range N, PowerSeries.coeff i (PowerSeries.monomial n a) * u ^ i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hne : i ≠ n := by intro h; subst h; exact hn (Finset.mem_range.1 hi)
        simp [PowerSeries.coeff_monomial, hne]
      rw [hz, eval_monomial, zero_add]
      have hle : N ≤ n := not_lt.1 hn
      conv_lhs => rw [← Nat.add_sub_cancel' hle]
      ring

theorem mul_mem {N : ℕ} {u y z : T} {F G : PowerSeries T} (h1 : Closure N u y F) (h2 : Closure N u z G) :
    Closure N u (y * z) (F * G) := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨s, rfl⟩ := h2
  obtain ⟨q, hq⟩ := polynomial_mem N u (PowerSeries.trunc N F * PowerSeries.trunc N G)
  rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc, eval_mul] at hq
  refine ⟨q + (PowerSeries.trunc N F).eval u * s + r * (PowerSeries.trunc N G).eval u +
    u ^ N * r * s, ?_⟩
  linear_combination hq

theorem inv_mem {N : ℕ} {u y y' : T} {F F' : PowerSeries T} (h : Closure N u y F) (hy : y * y' = 1)
    (hF : F * F' = 1) : Closure N u y' F' := by
  cases N with
  | zero => exact zero_mem _ _ _
  | succ n =>
    obtain ⟨q, hq⟩ := mul_mem h (trunc_mem (n + 1) u F')
    rw [hF, PowerSeries.trunc_one, eval_one] at hq
    refine ⟨-(y' * q), ?_⟩
    linear_combination (-y') * hq + (PowerSeries.trunc (n + 1) F').eval u * hy

end

section
variable {k : Type*} [CommRing k] {σ : Type*} {T : Type*} [CommRing T] [Algebra k T]

noncomputable def eval (a : σ → T) (x : T) : (MvPolynomial σ k)[X] →+* T :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval a).toRingHom x

theorem eval_apply (a : σ → T) (x : T) (H : (MvPolynomial σ k)[X]) :
    eval a x H = H.eval₂ (MvPolynomial.aeval a).toRingHom x := rfl

@[simp] theorem eval_C (a : σ → T) (x : T) (c : MvPolynomial σ k) :
    eval a x (Polynomial.C c) = MvPolynomial.aeval a c := by simp [eval_apply]

@[simp] theorem eval_X (a : σ → T) (x : T) : eval (k := k) a x Polynomial.X = x := by simp [eval_apply]

theorem eval_sub_mem (I : Ideal T) {a a' : σ → T} {x x' : T} (ha : ∀ j, a j - a' j ∈ I)
    (hx : x - x' ∈ I) (H : (MvPolynomial σ k)[X]) : eval a x H - eval a' x' H ∈ I := by
  rw [← Ideal.Quotient.eq]
  simp only [eval_apply, Polynomial.hom_eval₂]
  have h1 : (Ideal.Quotient.mk I).comp (MvPolynomial.aeval (R := k) a).toRingHom =
      (Ideal.Quotient.mk I).comp (MvPolynomial.aeval (R := k) a').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simpa using Ideal.Quotient.eq.2 (ha j)
  rw [h1, Ideal.Quotient.eq.2 hx]

theorem map_eval {T' : Type*} [CommRing T'] [Algebra k T'] (ψ : T →+* T')
    (hψ : ∀ c : k, ψ (algebraMap k T c) = algebraMap k T' c) (a : σ → T) (x : T)
    (H : (MvPolynomial σ k)[X]) : ψ (eval a x H) = eval (fun j => ψ (a j)) (ψ x) H := by
  simp only [eval_apply, Polynomial.hom_eval₂]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp [hψ]
  · intro j; simp

theorem algHom_map_eval {T' : Type*} [CommRing T'] [Algebra k T'] (ψ : T →ₐ[k] T') (a : σ → T) (x : T)
    (H : (MvPolynomial σ k)[X]) : ψ (eval a x H) = eval (fun j => ψ (a j)) (ψ x) H :=
  map_eval ψ.toRingHom ψ.commutes a x H

theorem eval_mem_of_mem {N : ℕ} {u : T} (a : σ → T) (b : σ → PowerSeries T) (hab : ∀ j, Closure N u (a j) (b j))
    {y : T} {F : PowerSeries T} (hy : Closure N u y F) (H : (MvPolynomial σ k)[X]) :
    Closure N u (eval a y H) (eval b F H) := by
  have base : ∀ c : MvPolynomial σ k, Closure N u (MvPolynomial.aeval a c) (MvPolynomial.aeval b c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C c =>
      have := polynomial_mem N u (Polynomial.C (algebraMap k T c))
      simpa [Polynomial.coe_C, PowerSeries.algebraMap_apply] using this
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p j hp => simpa using mul_mem hp (hab j)
  induction H using Polynomial.induction_on with
  | C c => simpa using base c
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n c ih =>
    have := mul_mem ih hy
    simpa [pow_succ, mul_assoc] using this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def integralAlgebra : Subalgebra (valuationRing k w) Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := c.2

def maximalIdeal (R : Subalgebra (valuationRing k w) Ω) (hR : ∀ x ∈ R, w x ≤ 1) : Ideal R where
  carrier := {x | w (x : Ω) < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
    calc w c * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right (hR c c.2) (by positivity)
      _ < 1 := by rw [one_mul]; exact hx

theorem eval_lift (R : Subalgebra (valuationRing k w) Ω) {σ : Type*} {a : σ → Ω} {x : Ω} (ha : ∀ j, a j ∈ R)
    (hx : x ∈ R) (H : (MvPolynomial σ (valuationRing k w))[X]) :
    eval a x H = ((eval (fun j => (⟨a j, ha j⟩ : R)) (⟨x, hx⟩ : R) H : R) : Ω) := by
  have := map_eval (R.val : R →+* Ω) (fun c => R.val.commutes c) (fun j => (⟨a j, ha j⟩ : R))
    (⟨x, hx⟩ : R) H
  exact this.symm

theorem eval_close (R : Subalgebra (valuationRing k w) Ω) (hR : ∀ x ∈ R, w x ≤ 1) {σ : Type*} {a a' : σ → Ω} {x x' : Ω}
    (ha : ∀ j, a j ∈ R) (ha' : ∀ j, a' j ∈ R) (hx : x ∈ R) (hx' : x' ∈ R)
    (hd : ∀ j, w (a j - a' j) < 1) (hdx : w (x - x') < 1) (H : (MvPolynomial σ (valuationRing k w))[X]) :
    w (eval a x H - eval a' x' H) < 1 := by
  have := eval_sub_mem (maximalIdeal R hR) (a := fun j => (⟨a j, ha j⟩ : R)) (a' := fun j => (⟨a' j, ha' j⟩ : R))
    (x := ⟨x, hx⟩) (x' := ⟨x', hx'⟩) (fun j => hd j) hdx H
  rw [eval_lift R ha hx, eval_lift R ha' hx']
  exact this

end

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
