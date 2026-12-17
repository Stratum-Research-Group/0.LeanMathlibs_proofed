import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.AdicLifts
section

open Polynomial

section

variable {K : Type*} [Field K] {N : ℕ}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial (K : Type*) [Field K] (N : ℕ) := K[X] ⧸ Ideal.span {(X : K[X]) ^ N}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N := Ideal.Quotient.mk _ X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_eq_zero : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) ^ N = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero (hN : 1 ≤ N) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N →+* K :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    simp [eval_mul, eval_pow, zero_pow (by omega : N ≠ 0)])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_mk (hN : 1 ≤ N) (f : K[X]) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ N}) f) = f.eval 0 :=
  Ideal.Quotient.lift_mk _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_algebraMap (hN : 1 ≤ N) (a : K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN (algebraMap K (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) a) = a := by
  rw [← Ideal.Quotient.mk_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_mk, Polynomial.algebraMap_eq, eval_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_nilGenerator (hN : 1 ≤ N) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_mk, eval_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_surjective (hN : 1 ≤ N) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N →+* K) :=
  fun a => ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_algebraMap hN a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.eq_nilGenerator_mul_of_evalZero_eq_zero (hN : 1 ≤ N) {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN y = 0) : ∃ z, y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator * z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_mk, ← coeff_zero_eq_eval_zero, ← X_dvd_iff] at hy
  obtain ⟨g, rfl⟩ := hy
  exact ⟨Ideal.Quotient.mk _ g, by rw [map_mul]; rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_ker_isNilpotent (hN : 1 ≤ N) : IsNilpotent (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N →+* K)) := by
  refine ⟨N, ?_⟩
  have hle : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N →+* K) ≤ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator} := by
    intro y hy
    obtain ⟨z, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.eq_nilGenerator_mul_of_evalZero_eq_zero hN hy
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  refine (Ideal.pow_right_mono hle N).trans ?_
  rw [Ideal.span_singleton_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_eq_zero, Ideal.span_singleton_eq_bot.2 rfl]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.isUnit_of_evalZero_ne_zero (hN : 1 ≤ N) {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN y ≠ 0) : IsUnit y := by
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.eq_nilGenerator_mul_of_evalZero_eq_zero hN (y := y - algebraMap K _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN y)) (by rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_algebraMap, sub_self])
  have hnil : IsNilpotent (y - algebraMap K _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN y)) := ⟨N, by rw [hz, mul_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_eq_zero, zero_mul]⟩
  have hu : IsUnit (algebraMap K (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN y)) := (IsUnit.mk0 _ hy).map _
  have := hnil.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [add_sub_cancel] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_ne_zero (k : ℕ) (hk : k < N) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) ^ k ≠ 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro h
  have := h k hk
  rw [coeff_X_pow_self] at this
  exact one_ne_zero this

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) (k : ℕ) : Prop := ∃ e ≤ k, ∃ u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N, IsUnit u ∧ y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator ^ e * u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit {u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} (hu : IsUnit u) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost u 0 := ⟨0, le_rfl, u, hu, by rw [pow_zero, one_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) 1 := ⟨1, le_rfl, 1, isUnit_one, by rw [pow_one, mul_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_mono {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} {k k' : ℕ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost y k) (hk : k ≤ k') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost y k' := by
  obtain ⟨e, he, u, hu, rfl⟩ := h
  exact ⟨e, he.trans hk, u, hu, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_mul {y y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} {k k' : ℕ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost y k) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost y' k') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (y * y') (k + k') := by
  obtain ⟨e, he, u, hu, rfl⟩ := h
  obtain ⟨e', he', u', hu', rfl⟩ := h'
  exact ⟨e + e', by omega, u * u', hu.mul hu', by rw [pow_add]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_pow {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} {k : ℕ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost y k) (m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (y ^ m) (k * m) := by
  induction m with
  | zero => rw [pow_zero, mul_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit isUnit_one
  | succ m ih => rw [pow_succ, mul_add, mul_one]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_mul ih h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_prod {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N) (k : ι → ℕ) (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (f i) (k i)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit isUnit_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ne_zero_of_hasOrderAtMost {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K N} {k : ℕ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost y k) (hk : k < N) : y ≠ 0 := by
  obtain ⟨e, he, u, hu, rfl⟩ := h
  intro h0
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_ne_zero e (by omega) ((hu.mul_left_eq_zero).1 h0)

end

section

variable {A B R K : Type*} [CommRing A] [CommRing B] [CommRing R] [CommRing K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_lift_of_formallySmooth_nilpotent (φ : A →+* B) (hφ : φ.FormallySmooth) (π : R →+* K) (hπ : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π)) (g0 : A →+* R) (ρ : B →+* K) (h : ρ.comp φ = π.comp g0) :
    ∃ g : B →+* R, g.comp φ = g0 ∧ π.comp g = ρ := by
  letI := φ.toAlgebra
  letI : Algebra A R := g0.toAlgebra
  letI : Algebra A K := (π.comp g0).toAlgebra
  haveI : Algebra.FormallySmooth A B := hφ
  let πa : R →ₐ[A] K := { π with commutes' := fun a => rfl }
  let ρa : B →ₐ[A] K := { ρ with commutes' := fun a => RingHom.congr_fun h a }
  let L := Algebra.FormallySmooth.liftOfSurjective ρa πa hπ hnil
  refine ⟨L.toRingHom, RingHom.ext fun a => L.commutes a, RingHom.ext fun b => ?_⟩
  exact Algebra.FormallySmooth.liftOfSurjective_apply ρa πa hπ hnil b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_adic_lift_of_formallySmooth {O : Type*} [CommRing O] (φ : A →+* B) (hφ : φ.FormallySmooth) (x : O)
    (hc : IsAdicComplete (Ideal.span {x}) O) (g0 : A →+* O) (η : B →+* O ⧸ Ideal.span {x})
    (h : η.comp φ = (Ideal.Quotient.mk _).comp g0) :
    ∃ g : B →+* O, g.comp φ = g0 ∧ (Ideal.Quotient.mk _).comp g = η := by
  letI := φ.toAlgebra
  letI : Algebra A O := g0.toAlgebra
  haveI : Algebra.FormallySmooth A B := hφ
  let ηa : B →ₐ[A] O ⧸ Ideal.span {x} := { η with commutes' := fun a => RingHom.congr_fun h a }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := Ideal.span {x}) ηa
  refine ⟨g.toRingHom, RingHom.ext fun a => g.commutes a, RingHom.ext fun b => ?_⟩
  exact AlgHom.congr_fun hg b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_chart_deformation {n : ℕ} {S : Type*} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (π : R →+* K)
    (hπ : Function.Surjective π) (hnil : IsNilpotent (RingHom.ker π)) (ρ : S →+* K) (c : Fin n → R)
    (hc : ∀ l, π (c l) = ρ (C.coord l)) :
    ∃ σ : S →+* R, (∀ l, σ (C.coord l) = c l) ∧ π.comp σ = ρ := by
  have hsm : C.τ.FormallySmooth := by
    letI := C.τ.toAlgebra
    haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
    show Algebra.FormallySmooth (MvPolynomial (Fin n) ℤ) S
    infer_instance
  let h0 : MvPolynomial (Fin n) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) c
  obtain ⟨σ, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_lift_of_formallySmooth_nilpotent C.τ hsm π hπ hnil h0 ρ (by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((ρ.comp C.τ).comp MvPolynomial.C)
        ((π.comp h0).comp MvPolynomial.C)) r
    · intro l
      simp only [RingHom.comp_apply, h0, MvPolynomial.eval₂Hom_X']
      rw [hc l]; rfl)
  refine ⟨σ, fun l => ?_, h2⟩
  have := RingHom.congr_fun h1 (MvPolynomial.X l)
  simpa [h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] using this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.AdicLifts
