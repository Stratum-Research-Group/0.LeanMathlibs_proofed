import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IntegralDegreeBound

variable {e : ℕ}

def degree (d : Fin (e + 1) →₀ ℕ) : ℕ := ∑ i, d i

noncomputable def tau (N : ℕ) (d : Fin (e + 1) →₀ ℕ) : Fin (e + 1) →₀ ℕ :=
  Finsupp.update d 0 (N - degree d)

theorem degree_eq (d : Fin (e + 1) →₀ ℕ) : degree d = d 0 + ∑ k : Fin e, d k.succ := by
  simp [degree, Fin.sum_univ_succ]

theorem tau_zero (N : ℕ) (d : Fin (e + 1) →₀ ℕ) : tau N d 0 = N - degree d := by
  simp [tau]

theorem tau_succ (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (k : Fin e) : tau N d k.succ = d k.succ := by
  simp [tau, Fin.succ_ne_zero]

theorem degree_tau (N : ℕ) (d : Fin (e + 1) →₀ ℕ) : degree (tau N d) = N - degree d + ∑ k : Fin e, d k.succ := by
  rw [degree_eq, tau_zero]
  simp only [tau_succ]

theorem degree_tau_le (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (h : degree d ≤ N) : degree (tau N d) ≤ N := by
  have := degree_eq d
  rw [degree_tau]
  omega

theorem tau_tau (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (h : degree d ≤ N) : tau N (tau N d) = d := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [tau_zero, degree_tau]
    have := degree_eq d
    omega
  · rw [tau_succ, tau_succ]

theorem tau_injective (N : ℕ) {d d' : Fin (e + 1) →₀ ℕ} (h : degree d ≤ N) (h' : degree d' ≤ N)
    (hh : tau N d = tau N d') : d = d' := by
  rw [← tau_tau N d h, hh, tau_tau N d' h']

theorem degree_le_of_mem {κ : Type u} [CommRing κ] {P : MvPolynomial (Fin (e + 1)) κ}
    {d : Fin (e + 1) →₀ ℕ} (h : d ∈ P.support) : degree d ≤ P.totalDegree := by
  have := le_totalDegree h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

section
variable {F : Type u} [Field F] (x0 : F) (xs : Fin e → F)

noncomputable def scaledValuation : Fin (e + 1) → F := Fin.cons x0⁻¹ (fun k => xs k / x0)

def coordinateValuation : Fin (e + 1) → F := Fin.cons x0 xs

theorem prod_eq_one (hx0 : x0 ≠ 0) (N : ℕ) (d : Fin (e + 1) →₀ ℕ) (h : degree d ≤ N) :
    ∏ i, coordinateValuation x0 xs i ^ tau N d i = x0 ^ N * ∏ i, scaledValuation x0 xs i ^ d i := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [coordinateValuation, scaledValuation, Fin.cons_zero, Fin.cons_succ, tau_zero, tau_succ, div_pow, inv_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hd := degree_eq d
  have hN : N = (N - degree d) + d 0 + ∑ k : Fin e, d k.succ := by omega
  conv_rhs => rw [hN]
  have h1 : x0 ^ d 0 ≠ 0 := pow_ne_zero _ hx0
  have h2 : x0 ^ (∑ k : Fin e, d k.succ) ≠ 0 := pow_ne_zero _ hx0
  rw [pow_add, pow_add]
  field_simp

end

section
variable {κ : Type u} [Field κ] {F : Type u} [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F]

noncomputable def baseCoordinate (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] : F :=
  algebraMap (MvPolynomial (Fin (e + 1)) κ) F (X 0)

noncomputable def coordinates (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] :
    Fin e → F := fun k => algebraMap (MvPolynomial (Fin (e + 1)) κ) F (X k.succ)

noncomputable def phi (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] :
    κ →+* F := (algebraMap (MvPolynomial (Fin (e + 1)) κ) F).comp C

noncomputable def psi (e : ℕ) (κ F) [Field κ] [Field F] [Algebra (MvPolynomial (Fin (e + 1)) κ) F] :
    MvPolynomial (Fin (e + 1)) κ →+* F := eval₂Hom (phi e κ F) (scaledValuation (baseCoordinate e κ F) (coordinates e κ F))

noncomputable def quotientHeight (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) : MvPolynomial (Fin (e + 1)) κ :=
  ∑ d ∈ P.support, monomial (tau N d) (coeff d P)

theorem algebraMap_eq : (algebraMap (MvPolynomial (Fin (e + 1)) κ) F : MvPolynomial (Fin (e + 1)) κ →+* F) =
    eval₂Hom (phi e κ F) (coordinateValuation (baseCoordinate e κ F) (coordinates e κ F)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [phi]
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [coordinateValuation, baseCoordinate]
    · simp [coordinateValuation, coordinates]

theorem algebraMap_monomial (a : Fin (e + 1) →₀ ℕ) (c : κ) :
    algebraMap (MvPolynomial (Fin (e + 1)) κ) F (monomial a c) =
      phi e κ F c * ∏ i, coordinateValuation (baseCoordinate e κ F) (coordinates e κ F) i ^ a i := by
  rw [algebraMap_eq, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem psi_monomial (a : Fin (e + 1) →₀ ℕ) (c : κ) :
    psi e κ F (monomial a c) = phi e κ F c * ∏ i, scaledValuation (baseCoordinate e κ F) (coordinates e κ F) i ^ a i := by
  rw [psi, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

variable (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (e + 1)) κ) F))
include hinj

theorem X_zero_ne_zero : baseCoordinate e κ F ≠ 0 := by
  rw [baseCoordinate, map_ne_zero_iff _ hinj]
  exact X_ne_zero _

theorem integral_relation_exists (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N) :
    algebraMap _ F (quotientHeight N P) = baseCoordinate e κ F ^ N * psi e κ F P := by
  conv_rhs => rw [as_sum P]
  rw [quotientHeight, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [algebraMap_monomial, psi_monomial, prod_eq_one _ _ (X_zero_ne_zero hinj) N d ((degree_le_of_mem hd).trans h)]
  ring

theorem integral_relation_degree_le (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N) :
    psi e κ F (quotientHeight N P) * baseCoordinate e κ F ^ N = algebraMap _ F P := by
  conv_rhs => rw [as_sum P]
  rw [quotientHeight, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := (degree_le_of_mem hd).trans h
  rw [algebraMap_monomial, psi_monomial, ← tau_tau N d hd',
    prod_eq_one _ _ (X_zero_ne_zero hinj) N (tau N d) (degree_tau_le N d hd'), tau_tau N d hd']
  ring

omit hinj in
theorem degree_Q (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N) :
    (quotientHeight N P).totalDegree ≤ N := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have := (degree_le_of_mem hd).trans h
  refine (totalDegree_monomial_le _ _).trans ?_
  have := degree_tau N d
  have hd' := degree_eq d
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  change degree (tau N d) ≤ N
  omega

omit hinj in
theorem coeff_Q (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N)
    (d : Fin (e + 1) →₀ ℕ) (hd : d ∈ P.support) : coeff (tau N d) (quotientHeight N P) = coeff d P := by
  classical
  rw [quotientHeight, coeff_sum]
  rw [Finset.sum_eq_single d]
  · rw [coeff_monomial, if_pos rfl]
  · intro d' hd' hne
    rw [coeff_monomial, if_neg]
    intro hh
    exact hne (tau_injective N ((degree_le_of_mem hd').trans h) ((degree_le_of_mem hd).trans h) hh)
  · intro hn
    exact absurd hd hn

omit hinj in
theorem eq_zero_of_Q (N : ℕ) (P : MvPolynomial (Fin (e + 1)) κ) (h : P.totalDegree ≤ N)
    (hq : quotientHeight N P = 0) : P = 0 := by
  ext d
  by_cases hd : d ∈ P.support
  · rw [← coeff_Q N P h d hd, hq, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_zero_apply]
  · rw [notMem_support_iff.1 hd, MvPolynomial.coeff_zero_apply]

theorem psi_injective : Function.Injective (psi e κ F) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply eq_zero_of_Q P.totalDegree P le_rfl
  apply hinj
  rw [integral_relation_exists hinj _ P le_rfl, hP, mul_zero, map_zero]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IntegralDegreeBound
