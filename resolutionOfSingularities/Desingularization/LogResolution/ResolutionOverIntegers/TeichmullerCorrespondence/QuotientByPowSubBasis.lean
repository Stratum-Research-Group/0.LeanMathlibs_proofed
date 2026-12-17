import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues
open MvPolynomial

variable {R : Type*} [CommRing R] {n q : ℕ} [NeZero q]

def componentMod (q : ℕ) [NeZero q] (d : Fin n →₀ ℕ) : Fin n → Fin q := fun i => ⟨d i % q, Nat.mod_lt _ (NeZero.pos q)⟩

def componentDiv (q : ℕ) (d : Fin n →₀ ℕ) : Fin n → ℕ := fun i => d i / q

def prodPow (t : Fin n → R) (e : Fin n → ℕ) : R := ∏ i, t i ^ e i

noncomputable def prodXPow (e : Fin n → ℕ) : MvPolynomial (Fin n) R := ∏ i, X i ^ e i

noncomputable def reduceCoords (q : ℕ) [NeZero q] (t : Fin n → R) : MvPolynomial (Fin n) R →ₗ[R] ((Fin n → Fin q) → R) :=
  (basisMonomials (Fin n) R).constr R (fun d => prodPow t (componentDiv q d) • Pi.single (componentMod q d) (1 : R))

noncomputable def idealXPowSub (q : ℕ) (t : Fin n → R) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range fun i => X i ^ q - C (t i))

theorem reduceCoords_monomial (t : Fin n → R) (d : Fin n →₀ ℕ) (a : R) :
    reduceCoords q t (monomial d a) = a • prodPow t (componentDiv q d) • Pi.single (componentMod q d) (1 : R) := by
  have h : (monomial d a : MvPolynomial (Fin n) R) = a • basisMonomials (Fin n) R d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, reduceCoords, (basisMonomials (Fin n) R).constr_basis]

theorem prodXPow_eq_monomial (e : Fin n → ℕ) : (prodXPow e : MvPolynomial (Fin n) R) = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem prodPow_componentDiv_add_single (t : Fin n → R) (d : Fin n →₀ ℕ) (i : Fin n) :
    prodPow t (componentDiv q (d + Finsupp.single i q)) = t i * prodPow t (componentDiv q d) := by
  unfold prodPow componentDiv
  have h : ∀ j, t j ^ ((d + Finsupp.single i q) j / q) = (if j = i then t j else 1) * t j ^ (d j / q) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_div_right _ (NeZero.pos q), pow_succ, if_pos rfl,
        mul_comm]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero, if_neg hj, one_mul]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]

theorem componentMod_add_single (d : Fin n →₀ ℕ) (i : Fin n) : componentMod q (d + Finsupp.single i q) = componentMod q d := by
  funext j
  apply Fin.ext
  simp only [componentMod, Finsupp.add_apply]
  by_cases hj : j = i
  · subst hj; rw [Finsupp.single_eq_same, Nat.add_mod_right]
  · rw [Finsupp.single_eq_of_ne hj, add_zero]

theorem reduceCoords_mul_X_pow (t : Fin n → R) (i : Fin n) (f : MvPolynomial (Fin n) R) :
    reduceCoords q t (f * X i ^ q) = t i • reduceCoords q t f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [X_pow_eq_monomial, monomial_mul, mul_one, reduceCoords_monomial, reduceCoords_monomial, prodPow_componentDiv_add_single, componentMod_add_single,
      smul_comm (t i) a, mul_smul]
  | add f g hf hg => rw [add_mul, map_add, map_add, hf, hg, smul_add]

theorem reduceCoords_C_mul (t : Fin n → R) (r : R) (f : MvPolynomial (Fin n) R) :
    reduceCoords q t (C r * f) = r • reduceCoords q t f := by
  rw [C_mul', map_smul]

theorem reduceCoords_eq_zero_of_mem (t : Fin n → R) {g : MvPolynomial (Fin n) R} (hg : g ∈ idealXPowSub q t) : reduceCoords q t g = 0 := by
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hg
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_sub, map_sub, reduceCoords_mul_X_pow, mul_comm, reduceCoords_C_mul, sub_self]

theorem monomial_eq_C_mul_prodXPow (d : Fin n →₀ ℕ) (a : R) : (monomial d a : MvPolynomial (Fin n) R) = C a * prodXPow (fun i => d i) := by
  rw [prodXPow_eq_monomial, Finsupp.equivFunOnFinite_symm_coe, C_mul_monomial, mul_one]

section
variable (q) in
noncomputable abbrev quotientMk (t : Fin n → R) : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R ⧸ idealXPowSub q t :=
  Ideal.Quotient.mkₐ R (idealXPowSub q t)

theorem quotientMk_X_pow (t : Fin n → R) (i : Fin n) : quotientMk q t (X i ^ q) = algebraMap R _ (t i) := by
  rw [← (quotientMk q t).commutes, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem quotientMk_prodXPow (t : Fin n → R) (e : Fin n → ℕ) :
    quotientMk q t (prodXPow e) = prodPow t (fun i => e i / q) • quotientMk q t (prodXPow (fun i => e i % q)) := by
  have h : (prodXPow e : MvPolynomial (Fin n) R) = ∏ i, (X i ^ (e i % q) * (X i ^ q) ^ (e i / q)) := by
    unfold prodXPow
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [h, map_prod, Algebra.smul_def]
  have hk : ∀ i k, quotientMk q t ((X i ^ q) ^ k) = algebraMap R _ (t i) ^ k := fun i k => by rw [map_pow, quotientMk_X_pow]
  simp_rw [map_mul, hk]
  rw [Finset.prod_mul_distrib, mul_comm, prodPow, map_prod, prodXPow, map_prod]
  try simp only [map_pow]

theorem quotientMk_eq_sum (t : Fin n → R) (f : MvPolynomial (Fin n) R) :
    quotientMk q t f = ∑ e : Fin n → Fin q, reduceCoords q t f e • quotientMk q t (prodXPow (fun i => (e i : ℕ))) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [reduceCoords_monomial]
    conv_lhs => rw [monomial_eq_C_mul_prodXPow, ← smul_eq_C_mul, map_smul, quotientMk_prodXPow]
    rw [smul_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (componentMod q d), if_pos (Finset.mem_univ _)]
    rfl
  | add f g hf hg => rw [map_add, hf, hg, map_add, ← Finset.sum_add_distrib]; simp_rw [Pi.add_apply, add_smul]

theorem reduceCoords_prodXPow (t : Fin n → R) (e : Fin n → Fin q) :
    reduceCoords q t (prodXPow (fun i => (e i : ℕ))) = Pi.single e 1 := by
  rw [prodXPow_eq_monomial, reduceCoords_monomial, one_smul]
  have h1 : componentDiv q (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) = 0 := by
    funext i; exact Nat.div_eq_of_lt (e i).isLt
  have h2 : componentMod q (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) = e := by
    funext i; exact Fin.ext (Nat.mod_eq_of_lt (e i).isLt)
  rw [h1, h2, prodPow]
  simp

theorem linearIndependent_quotientMk_prodXPow (t : Fin n → R) : LinearIndependent R (fun e : Fin n → Fin q => quotientMk q t (prodXPow (fun i => (e i : ℕ)))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : quotientMk q t (∑ e : Fin n → Fin q, g e • prodXPow (fun i => (e i : ℕ))) = 0 := by
    rw [map_sum]; simpa only [map_smul] using hg
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
  have h1 := reduceCoords_eq_zero_of_mem t h0
  rw [map_sum] at h1
  simp only [map_smul, reduceCoords_prodXPow] at h1
  intro e
  have := congrFun h1 e
  simpa [Finset.sum_apply, Pi.single_apply] using this

theorem top_le_span_quotientMk_prodXPow (t : Fin n → R) :
    ⊤ ≤ Submodule.span R (Set.range fun e : Fin n → Fin q => quotientMk q t (prodXPow (fun i => (e i : ℕ)))) := by
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (idealXPowSub q t) x
  rw [quotientMk_eq_sum]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

variable (q) in
noncomputable def quotientBasis (t : Fin n → R) : Module.Basis (Fin n → Fin q) R (MvPolynomial (Fin n) R ⧸ idealXPowSub q t) :=
  Module.Basis.mk (linearIndependent_quotientMk_prodXPow t) (top_le_span_quotientMk_prodXPow t)

theorem quotientBasis_apply (t : Fin n → R) (e : Fin n → Fin q) : quotientBasis q t e = quotientMk q t (prodXPow (fun i => (e i : ℕ))) :=
  Module.Basis.mk_apply _ _ _

theorem equivFun_quotientMk (t : Fin n → R) (f : MvPolynomial (Fin n) R) : (quotientBasis q t).equivFun (quotientMk q t f) = reduceCoords q t f := by
  have h : quotientMk q t f = (quotientBasis q t).equivFun.symm (reduceCoords q t f) := by
    rw [Module.Basis.equivFun_symm_apply, quotientMk_eq_sum]
    simp_rw [quotientBasis_apply]
  rw [h, LinearEquiv.apply_symm_apply]

variable (q) in
noncomputable def mulMatrix (t : Fin n → R) (F : MvPolynomial (Fin n) R) : Matrix (Fin n → Fin q) (Fin n → Fin q) R :=
  Matrix.of fun e e' => reduceCoords q t (F * prodXPow (fun i => (e' i : ℕ))) e

theorem toMatrix_mulLeft_eq_mulMatrix (t : Fin n → R) (F : MvPolynomial (Fin n) R) :
    LinearMap.toMatrix (quotientBasis q t) (quotientBasis q t) (LinearMap.mulLeft R (quotientMk q t F)) = mulMatrix q t F := by
  ext e e'
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, quotientBasis_apply, ← map_mul, ← Module.Basis.equivFun_apply,
    equivFun_quotientMk]
  rfl

theorem charpoly_mulLeft (t : Fin n → R) (F : MvPolynomial (Fin n) R) :
    haveI := Module.Free.of_basis (quotientBasis q t)
    haveI := Module.Finite.of_basis (quotientBasis q t)
    (LinearMap.mulLeft R (quotientMk q t F)).charpoly = (mulMatrix q t F).charpoly := by
  have := Module.Free.of_basis (quotientBasis q t)
  have := Module.Finite.of_basis (quotientBasis q t)
  rw [← toMatrix_mulLeft_eq_mulMatrix, LinearMap.charpoly_toMatrix]

end

section
variable {R' : Type*} [CommRing R']

theorem reduceCoords_map (f : R →+* R') (t : Fin n → R) (g : MvPolynomial (Fin n) R) (e : Fin n → Fin q) :
    reduceCoords q (fun i => f (t i)) (MvPolynomial.map f g) e = f (reduceCoords q t g e) := by
  induction g using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [map_monomial, reduceCoords_monomial, reduceCoords_monomial]
    simp only [Pi.smul_apply, smul_eq_mul, prodPow, map_mul, map_prod, map_pow, Pi.single_apply]
    split_ifs <;> simp
  | add g h hg hh => rw [map_add, map_add, Pi.add_apply, hg, hh, map_add, Pi.add_apply, map_add]

theorem map_prodXPow (f : R →+* R') (e : Fin n → ℕ) : MvPolynomial.map f (prodXPow e) = prodXPow e := by
  simp [prodXPow, map_prod]

theorem mulMatrix_map (f : R →+* R') (t : Fin n → R) (F : MvPolynomial (Fin n) R) :
    (mulMatrix q t F).map f = mulMatrix q (fun i => f (t i)) (MvPolynomial.map f F) := by
  ext e e'
  simp only [Matrix.map_apply, mulMatrix, Matrix.of_apply]
  rw [← reduceCoords_map, map_mul, map_prodXPow]

end

section

noncomputable def liftEvalOfPowEq (t θ : Fin n → R) (hθ : ∀ i, θ i ^ q = t i) : (MvPolynomial (Fin n) R ⧸ idealXPowSub q t) →ₐ[R] R :=
  Ideal.Quotient.liftₐ (idealXPowSub q t) (aeval θ) (by
    intro a ha
    have hle : idealXPowSub q t ≤ RingHom.ker (aeval θ : MvPolynomial (Fin n) R →ₐ[R] R) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, hθ]
    exact RingHom.mem_ker.1 (hle ha))

theorem liftEvalOfPowEq_quotientMk (t θ : Fin n → R) (hθ : ∀ i, θ i ^ q = t i) (g : MvPolynomial (Fin n) R) :
    liftEvalOfPowEq t θ hθ (quotientMk q t g) = aeval θ g := by
  rw [liftEvalOfPowEq, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.lift_mk _ _ _

theorem pow_apply_quotientMk_X_and_apply_eq_aeval (t : Fin n → R) (ψ : (MvPolynomial (Fin n) R ⧸ idealXPowSub q t) →ₐ[R] R) :
    (∀ i, ψ (quotientMk q t (X i)) ^ q = t i) ∧ ∀ g, ψ (quotientMk q t g) = aeval (fun i => ψ (quotientMk q t (X i))) g := by
  refine ⟨fun i => ?_, fun g => ?_⟩
  · rw [← map_pow, ← map_pow, quotientMk_X_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · have h : ψ.comp (quotientMk q t) = aeval (fun i => ψ (quotientMk q t (X i))) := MvPolynomial.algHom_ext fun i => by simp
    exact congrArg (fun φ : MvPolynomial (Fin n) R →ₐ[R] R => φ g) h

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues
