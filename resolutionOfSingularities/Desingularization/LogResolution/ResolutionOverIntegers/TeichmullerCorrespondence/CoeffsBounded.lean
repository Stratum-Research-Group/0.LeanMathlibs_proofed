import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.GaussPointMvPolynomial

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots

variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

theorem apply_sum_le_of_forall_le (hna : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → Kf) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

section
variable {σ : Type*}

def CoeffsBounded (v : AbsoluteValue Kf ℝ) (M : ℝ) (P : MvPolynomial σ Kf) : Prop := ∀ β, v (P.coeff β) ≤ M

theorem coeffsBounded_add (hna : IsNonarchimedean v) {M : ℝ} {P Q : MvPolynomial σ Kf} (hP : CoeffsBounded v M P) (hQ : CoeffsBounded v M Q) :
    CoeffsBounded v M (P + Q) := fun β => by
  rw [MvPolynomial.coeff_add_apply]
  exact (hna _ _).trans (max_le (hP β) (hQ β))

theorem coeffsBounded_mul (hna : IsNonarchimedean v) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) {P Q : MvPolynomial σ Kf}
    (hP : CoeffsBounded v M P) (hQ : CoeffsBounded v N Q) : CoeffsBounded v (M * N) (P * Q) := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  apply apply_sum_le_of_forall_le hna _ _ (mul_nonneg hM hN)
  intro x _
  rw [map_mul]
  exact mul_le_mul (hP _) (hQ _) (v.nonneg _) hM

theorem coeffsBounded_C {M : ℝ} (hM : 0 ≤ M) {c : Kf} (hc : v c ≤ M) : CoeffsBounded v M (MvPolynomial.C c : MvPolynomial σ Kf) :=
  fun β => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa using hM

theorem coeffsBounded_one : CoeffsBounded v 1 (1 : MvPolynomial σ Kf) := by
  have := coeffsBounded_C (σ := σ) (v := v) zero_le_one (c := 1) (by simp)
  simpa using this

theorem coeffsBounded_X (i : σ) : CoeffsBounded v 1 (MvPolynomial.X i : MvPolynomial σ Kf) := fun β => by
  classical
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

theorem coeffsBounded_pow (hna : IsNonarchimedean v) {P : MvPolynomial σ Kf} (hP : CoeffsBounded v 1 P) : ∀ n : ℕ, CoeffsBounded v 1 (P ^ n)
  | 0 => by simpa using coeffsBounded_one
  | n + 1 => by
    rw [pow_succ]
    have := coeffsBounded_mul hna zero_le_one zero_le_one (coeffsBounded_pow hna hP n) hP
    simpa using this

theorem coeffsBounded_prod (hna : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ Kf)
    (h : ∀ i ∈ s, CoeffsBounded v 1 (f i)) : CoeffsBounded v 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsBounded_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have := coeffsBounded_mul hna zero_le_one zero_le_one (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa using this

theorem coeffsBounded_sum (hna : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ Kf) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ∈ s, CoeffsBounded v M (f i)) : CoeffsBounded v M (∑ i ∈ s, f i) := fun β => by
  rw [MvPolynomial.coeff_sum]
  exact apply_sum_le_of_forall_le hna _ _ hM fun i hi => h i hi β

theorem coeffsBounded_aeval (hna : IsNonarchimedean v) {τ : Type*} {M : ℝ} (hM : 0 ≤ M) {Q : MvPolynomial τ Kf}
    (hQ : CoeffsBounded v M Q) (s : τ → MvPolynomial σ Kf) (hs : ∀ i, CoeffsBounded v 1 (s i)) :
    CoeffsBounded v M (MvPolynomial.aeval s Q) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply coeffsBounded_sum hna _ _ hM
  intro d _
  have h1 : CoeffsBounded v 1 (∏ i ∈ d.support, s i ^ d i) :=
    coeffsBounded_prod hna _ _ fun i _ => coeffsBounded_pow hna (hs i) _
  have h2 := coeffsBounded_mul hna hM zero_le_one (coeffsBounded_C (σ := σ) hM (hQ d)) h1
  rw [mul_one] at h2
  simpa [MvPolynomial.algebraMap_eq] using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
