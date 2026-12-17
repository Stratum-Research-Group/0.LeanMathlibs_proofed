import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion

section
variable {T : Type*} [CommRing T]

def ApproxByTruncation (N : ℕ) (u y : T) (F : PowerSeries T) : Prop :=
  ∃ r, y = (PowerSeries.trunc N F).eval u + u ^ N * r

theorem trunc_eval_eq_sum (N : ℕ) (u : T) (F : PowerSeries T) :
    (PowerSeries.trunc N F).eval u = ∑ i ∈ Finset.range N, PowerSeries.coeff i F * u ^ i := by
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range]
  rfl

theorem approxByTruncation_zero (u y : T) (F : PowerSeries T) : ApproxByTruncation 0 u y F := ⟨y, by simp⟩

theorem approxByTruncation_add {N : ℕ} {u y z : T} {F G : PowerSeries T} (h1 : ApproxByTruncation N u y F) (h2 : ApproxByTruncation N u z G) :
    ApproxByTruncation N u (y + z) (F + G) := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨s, rfl⟩ := h2
  exact ⟨r + s, by rw [map_add, eval_add]; ring⟩

theorem approxByTruncation_trunc (N : ℕ) (u : T) (F : PowerSeries T) : ApproxByTruncation N u ((PowerSeries.trunc N F).eval u) F :=
  ⟨0, by simp⟩

theorem approxByTruncation_polynomial (N : ℕ) (u : T) (P : T[X]) : ApproxByTruncation N u (P.eval u) (P : PowerSeries T) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have := approxByTruncation_add hp hq
    rwa [← eval_add, ← Polynomial.coe_add] at this
  | monomial n a =>
    rw [Polynomial.coe_monomial, ApproxByTruncation, trunc_eval_eq_sum]
    by_cases hn : n < N
    · refine ⟨0, ?_⟩
      simp only [PowerSeries.coeff_monomial, mul_zero, add_zero, eval_monomial]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 hn) h
    · refine ⟨a * u ^ (n - N), ?_⟩
      have : ∑ i ∈ Finset.range N, PowerSeries.coeff i (PowerSeries.monomial n a) * u ^ i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have : i ≠ n := by intro h; subst h; exact hn (Finset.mem_range.1 hi)
        simp [PowerSeries.coeff_monomial, this]
      rw [this, eval_monomial, zero_add]
      have hle : N ≤ n := not_lt.1 hn
      conv_lhs => rw [← Nat.add_sub_cancel' hle]
      ring

theorem approxByTruncation_mul {N : ℕ} {u y z : T} {F G : PowerSeries T} (h1 : ApproxByTruncation N u y F) (h2 : ApproxByTruncation N u z G) :
    ApproxByTruncation N u (y * z) (F * G) := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨s, rfl⟩ := h2
  obtain ⟨q, hq⟩ := approxByTruncation_polynomial N u (PowerSeries.trunc N F * PowerSeries.trunc N G)
  rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc, eval_mul] at hq
  refine ⟨q + (PowerSeries.trunc N F).eval u * s + r * (PowerSeries.trunc N G).eval u +
    u ^ N * r * s, ?_⟩
  linear_combination hq

theorem approxByTruncation_inv {N : ℕ} {u y y' : T} {F F' : PowerSeries T} (h : ApproxByTruncation N u y F) (hy : y * y' = 1)
    (hF : F * F' = 1) : ApproxByTruncation N u y' F' := by
  cases N with
  | zero => exact approxByTruncation_zero _ _ _
  | succ n =>
    obtain ⟨q, hq⟩ := approxByTruncation_mul h (approxByTruncation_trunc (n + 1) u F')
    rw [hF, PowerSeries.trunc_one, eval_one] at hq
    refine ⟨-(y' * q), ?_⟩
    linear_combination (-y') * hq + (PowerSeries.trunc (n + 1) F').eval u * hy

end

section
variable {k : Type*} [Field k] {σ : Type*} {T : Type*} [CommRing T] [Algebra k T]

noncomputable def evalPoint (a : σ → T) (x : T) : (MvPolynomial σ k)[X] →+* T :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval a).toRingHom x

theorem evalPoint_apply (a : σ → T) (x : T) (H : (MvPolynomial σ k)[X]) :
    evalPoint a x H = H.eval₂ (MvPolynomial.aeval a).toRingHom x := rfl

@[simp] theorem evalPoint_C (a : σ → T) (x : T) (c : MvPolynomial σ k) :
    evalPoint a x (Polynomial.C c) = MvPolynomial.aeval a c := by simp [evalPoint_apply]

@[simp] theorem evalPoint_X (a : σ → T) (x : T) : evalPoint (k := k) a x Polynomial.X = x := by simp [evalPoint_apply]

theorem evalPoint_sub_evalPoint_mem (I : Ideal T) {a a' : σ → T} {x x' : T} (ha : ∀ j, a j - a' j ∈ I)
    (hx : x - x' ∈ I) (H : (MvPolynomial σ k)[X]) : evalPoint a x H - evalPoint a' x' H ∈ I := by
  rw [← Ideal.Quotient.eq]
  simp only [evalPoint_apply, Polynomial.hom_eval₂]
  have h1 : (Ideal.Quotient.mk I).comp (MvPolynomial.aeval (R := k) a).toRingHom =
      (Ideal.Quotient.mk I).comp (MvPolynomial.aeval (R := k) a').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simpa using Ideal.Quotient.eq.2 (ha j)
  rw [h1, Ideal.Quotient.eq.2 hx]

theorem map_evalPoint {T' : Type*} [CommRing T'] [Algebra k T'] (ψ : T →+* T')
    (hψ : ∀ c : k, ψ (algebraMap k T c) = algebraMap k T' c) (a : σ → T) (x : T)
    (H : (MvPolynomial σ k)[X]) : ψ (evalPoint a x H) = evalPoint (fun j => ψ (a j)) (ψ x) H := by
  simp only [evalPoint_apply, Polynomial.hom_eval₂]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp [hψ]
  · intro j; simp

theorem map_evalPoint_algHom {T' : Type*} [CommRing T'] [Algebra k T'] (ψ : T →ₐ[k] T') (a : σ → T) (x : T)
    (H : (MvPolynomial σ k)[X]) : ψ (evalPoint a x H) = evalPoint (fun j => ψ (a j)) (ψ x) H :=
  map_evalPoint ψ.toRingHom ψ.commutes a x H

theorem approxByTruncation_evalPoint {N : ℕ} {u : T} (a : σ → T) (b : σ → PowerSeries T) (hab : ∀ j, ApproxByTruncation N u (a j) (b j))
    {y : T} {F : PowerSeries T} (hy : ApproxByTruncation N u y F) (H : (MvPolynomial σ k)[X]) :
    ApproxByTruncation N u (evalPoint a y H) (evalPoint b F H) := by
  have base : ∀ c : MvPolynomial σ k, ApproxByTruncation N u (MvPolynomial.aeval a c) (MvPolynomial.aeval b c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C c =>
      have := approxByTruncation_polynomial N u (Polynomial.C (algebraMap k T c))
      simpa [Polynomial.coe_C, PowerSeries.algebraMap_apply] using this
    | add p q hp hq => simpa using approxByTruncation_add hp hq
    | mul_X p j hp => simpa using approxByTruncation_mul hp (hab j)
  induction H using Polynomial.induction_on with
  | C c => simpa using base c
  | add p q hp hq => simpa using approxByTruncation_add hp hq
  | monomial n c ih =>
    have := approxByTruncation_mul ih hy
    simpa [pow_succ, mul_assoc] using this

theorem dvd_of_evalPoint_eq_zero [Finite σ] {Ω : Type*} [Field Ω] [Algebra k Ω] {t : σ → Ω}
    (ht : AlgebraicIndependent k t) {G : (MvPolynomial σ k)[X]} (hG : G.Monic) (hirr : Irreducible G)
    {θ : Ω} (hθ : evalPoint t θ G = 0) {H : (MvPolynomial σ k)[X]} (hH : evalPoint t θ H = 0) : G ∣ H := by
  classical
  let K := FractionRing (MvPolynomial σ k)
  have hinj : Function.Injective (MvPolynomial.aeval t : MvPolynomial σ k →ₐ[k] Ω).toRingHom := ht
  let L : K →+* Ω := IsFractionRing.lift hinj
  have hL : L.comp (algebraMap (MvPolynomial σ k) K) = (MvPolynomial.aeval t).toRingHom := by
    ext c
    · simp [L, IsFractionRing.lift_algebraMap]
    · simp [L, IsFractionRing.lift_algebraMap]
  have hirrK : Irreducible (G.map (algebraMap (MvPolynomial σ k) K)) :=
    (hG.irreducible_iff_irreducible_map_fraction_map).1 hirr
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hG]
  by_contra hR
  have hevR : evalPoint t θ (H %ₘ G) = 0 := by
    have h2 := congrArg (evalPoint t θ) (Polynomial.modByMonic_add_div H G)
    rw [map_add, map_mul, hθ, hH] at h2
    simpa using h2
  have hinjK := IsFractionRing.injective (MvPolynomial σ k) K
  have hRK : (H %ₘ G).map (algebraMap (MvPolynomial σ k) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinjK).2 hR
  have hndvd : ¬ G.map (algebraMap (MvPolynomial σ k) K) ∣ (H %ₘ G).map (algebraMap _ K) := by
    intro hd
    have := Polynomial.degree_le_of_dvd hd hRK
    rw [Polynomial.degree_map_eq_of_injective hinjK, Polynomial.degree_map_eq_of_injective hinjK] at this
    exact absurd (Polynomial.degree_modByMonic_lt H hG) (not_lt.2 this)
  obtain ⟨a, b, hab⟩ := (hirrK.coprime_iff_not_dvd).2 hndvd
  have := congrArg (Polynomial.eval₂ L θ) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hL, eval₂_one] at this
  rw [← evalPoint_apply, ← evalPoint_apply, hθ, hevR] at this
  simp at this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_algebraMap_le_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (c : k) : w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

def valuationSubalgebra (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : Subalgebra k Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := valuation_algebraMap_le_one hw c

def valLtOneIdeal (R : Subalgebra k Ω) (hR : ∀ x ∈ R, w x ≤ 1) : Ideal R where
  carrier := {x | w (x : Ω) < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
    calc w c * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right (hR c c.2) (by positivity)
      _ < 1 := by rw [one_mul]; exact hx

theorem evalPoint_eq_coe_evalPoint_subalgebra (R : Subalgebra k Ω) {σ : Type*} {a : σ → Ω} {x : Ω} (ha : ∀ j, a j ∈ R)
    (hx : x ∈ R) (H : (MvPolynomial σ k)[X]) :
    evalPoint a x H = ((evalPoint (fun j => (⟨a j, ha j⟩ : R)) (⟨x, hx⟩ : R) H : R) : Ω) := by
  have := map_evalPoint (R.val : R →+* Ω) (fun c => R.val.commutes c) (fun j => (⟨a j, ha j⟩ : R))
    (⟨x, hx⟩ : R) H
  exact this.symm

theorem valuation_evalPoint_sub_lt_one (R : Subalgebra k Ω) (hR : ∀ x ∈ R, w x ≤ 1) {σ : Type*} {a a' : σ → Ω} {x x' : Ω}
    (ha : ∀ j, a j ∈ R) (ha' : ∀ j, a' j ∈ R) (hx : x ∈ R) (hx' : x' ∈ R)
    (hd : ∀ j, w (a j - a' j) < 1) (hdx : w (x - x') < 1) (H : (MvPolynomial σ k)[X]) :
    w (evalPoint a x H - evalPoint a' x' H) < 1 := by
  have := evalPoint_sub_evalPoint_mem (valLtOneIdeal R hR) (a := fun j => (⟨a j, ha j⟩ : R)) (a' := fun j => (⟨a' j, ha' j⟩ : R))
    (x := ⟨x, hx⟩) (x' := ⟨x', hx'⟩) (fun j => hd j) hdx H
  rw [evalPoint_eq_coe_evalPoint_subalgebra R ha hx, evalPoint_eq_coe_evalPoint_subalgebra R ha' hx']
  exact this

end

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
