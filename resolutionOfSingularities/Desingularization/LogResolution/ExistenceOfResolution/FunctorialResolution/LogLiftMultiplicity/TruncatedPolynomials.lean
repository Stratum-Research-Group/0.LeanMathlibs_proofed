import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomials
section

open Polynomial

section
variable {K : Type*} [Field K]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial (K : Type*) [Field K] (N : ℕ) := K[X] ⧸ Ideal.span {(X : K[X]) ^ N}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX (N : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N := Ideal.Quotient.mk _ X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX_pow_eq_zero (N : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ N = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX_pow_ne_zero (N d : ℕ) (hd : d < N) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ d ≠ 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  have := Polynomial.natDegree_le_of_dvd h (pow_ne_zero _ X_ne_zero)
  simp only [natDegree_X_pow] at this
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.isNilpotent_truncatedX_pow_mul (N k : ℕ) (hk : 1 ≤ k) (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) : IsNilpotent ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ k * u) := by
  refine ⟨N, ?_⟩
  have : k * N = N + (k * N - N) := by
    have : N ≤ k * N := Nat.le_mul_of_pos_left N hk
    omega
  rw [mul_pow, ← pow_mul, this, pow_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX_pow_eq_zero, zero_mul, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.false_of_pow_mul_unit_eq_of_lt {N d1 d2 : ℕ} {u1 u2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N} (hu1 : IsUnit u1) (h1 : d1 < N) (hlt : d1 < d2)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ d1 * u1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ d2 * u2) : False := by
  have hnil : IsNilpotent (-(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ (d2 - d1) * u2)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.isNilpotent_truncatedX_pow_mul N (d2 - d1) (by omega) u2).neg
  have hunit : IsUnit (u1 + -(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ (d2 - d1) * u2)) :=
    hnil.isUnit_add_left_of_commute hu1 (Commute.all _ _)
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ d1 * (u1 + -(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ (d2 - d1) * u2)) = 0 := by
    rw [mul_add, h, mul_neg, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, add_neg_cancel]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX_pow_ne_zero N d1 h1 (hunit.mul_left_eq_zero.mp h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exponent_eq_of_pow_mul_unit_eq {N d1 d2 : ℕ} {u1 u2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N} (hu1 : IsUnit u1) (hu2 : IsUnit u2) (h1 : d1 < N) (h2 : d2 < N)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ d1 * u1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N ^ d2 * u2) : d1 = d2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.false_of_pow_mul_unit_eq_of_lt hu1 h1 hlt h
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.false_of_pow_mul_unit_eq_of_lt hu2 h2 hlt h.symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero (N : ℕ) (hN : 1 ≤ N) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N →+* K :=
  Ideal.Quotient.lift _ (Polynomial.constantCoeff) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    have : (X : K[X]) ∣ a := dvd_trans (dvd_pow_self X (by omega)) ha
    rw [X_dvd_iff] at this
    simpa [Polynomial.constantCoeff_apply] using this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero_mk (N : ℕ) (hN : 1 ≤ N) (f : K[X]) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero N hN (Ideal.Quotient.mk _ f) = f.coeff 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero, Polynomial.constantCoeff_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.ker_evalZero_le_span (N : ℕ) (hN : 1 ≤ N) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero (K := K) N hN) ≤ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)} := by
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero_mk] at hx
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hx
  rw [Ideal.mem_span_singleton, map_mul]
  exact ⟨_, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.isNilpotent_ker_evalZero (N : ℕ) (hN : 1 ≤ N) : IsNilpotent (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero (K := K) N hN)) := by
  refine ⟨N, ?_⟩
  rw [Ideal.zero_eq_bot, ← le_bot_iff]
  calc RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero (K := K) N hN) ^ N ≤ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)} ^ N :=
        Ideal.pow_right_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.ker_evalZero_le_span N hN) N
    _ = ⊥ := by rw [Ideal.span_singleton_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX_pow_eq_zero, Ideal.span_singleton_eq_bot]

end

section
variable {K : Type*} [Field K] {n : ℕ} {S : Type*} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.weightedEval (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ρ : S →+* K) (w : Fin n → ℕ) (N : ℕ) :
    MvPolynomial (Fin n) ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (fun m => Ideal.Quotient.mk _ (Polynomial.C (ρ (Ch.coord m)) + X ^ w m))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero_comp_weightedEval (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ρ : S →+* K) (w : Fin n → ℕ) (hw : ∀ m, 1 ≤ w m) (N : ℕ)
    (hN : 1 ≤ N) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero N hN).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.weightedEval Ch ρ w N) = ρ.comp Ch.τ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [eq_intCast MvPolynomial.C r]
    simp only [map_intCast]
  · intro m
    have hm : w m ≠ 0 := by have := hw m; omega
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.weightedEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero_mk, hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_hom_to_truncated_of_weights (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ρ : S →+* K) (w : Fin n → ℕ) (hw : ∀ m, 1 ≤ w m) (N : ℕ)
    (hN : 1 ≤ N) : ∃ ψ : S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N,
      ∀ m, ψ (Ch.coord m) = Ideal.Quotient.mk _ (Polynomial.C (ρ (Ch.coord m)) + X ^ w m) := by
  letI : Algebra (MvPolynomial (Fin n) ℤ) S := Ch.τ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.weightedEval Ch ρ w N).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) K := (ρ.comp Ch.τ).toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := Ch.etale
  let g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N →ₐ[MvPolynomial (Fin n) ℤ] K :=
    { _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero N hN with commutes' := fun r => RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero_comp_weightedEval Ch ρ w hw N hN) r }
  have hg : Function.Surjective g := fun c =>
    ⟨Ideal.Quotient.mk _ (Polynomial.C c), by simp [g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.evalZero_mk]⟩
  have hg' : IsNilpotent (RingHom.ker (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N →+* K)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.isNilpotent_ker_evalZero N hN
  let f : S →ₐ[MvPolynomial (Fin n) ℤ] K := { ρ with commutes' := fun r => rfl }
  let ψ := Algebra.FormallySmooth.liftOfSurjective f g hg hg'
  refine ⟨ψ.toRingHom, fun m => ?_⟩
  have := ψ.commutes (MvPolynomial.X m)
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.weightedEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, RingHom.algebraMap_toAlgebra] using this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomials
