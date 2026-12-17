import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.CommutativeAlgebra.MonomialProjection
import Desingularization.CommutativeAlgebra.ZeroVars
open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

theorem rescale_X_eq_C_mul_X {K : Type*} [CommRing K] {σ : Type} (a : σ → K) (i : σ) : rescale a (X i) = C (a i) * X i := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp [Finsupp.prod_single_index]
  · simp

theorem laurentMonomial_zero {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1
end

structure TaylorChartData (k K : Type u) [Field k] [Field K] [Algebra k K] where
  R : Subalgebra k K
  πR : Set K
  L : LogCoordinatesFFinite R πR
  τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K
  h0 : ∀ f, constantCoeff (τ f) = f
  hT : IsLogTaylorShape L 1 τ
  hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)
  hy : ∀ j, L.y j ≠ 0
  isU_iff : ∀ x : R, Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

abbrev TaylorVar := Fin Q.L.r ⊕ Fin Q.L.c ⊕ Fin Q.L.d

noncomputable def taylorFun (f : Q.R) : MvPowerSeries Q.TaylorVar Q.R := fun N => ⟨coeff N (Q.τ f), Q.hK f f.2 N⟩

theorem map_taylorFun (f : Q.R) : MvPowerSeries.map Q.R.val.toRingHom (Q.taylorFun f) = Q.τ f := by
  ext N; rw [coeff_map]; rfl

theorem map_val_injective : Function.Injective (MvPowerSeries.map (σ := Q.TaylorVar) Q.R.val.toRingHom) := by
  intro F G h; ext N
  have := congrArg (coeff N) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def taylorRingHom : Q.R →+* MvPowerSeries Q.TaylorVar Q.R where
  toFun := Q.taylorFun
  map_one' := Q.map_val_injective (by rw [map_taylorFun, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := Q.map_val_injective (by rw [map_taylorFun, map_mul, map_taylorFun, map_taylorFun, MulMemClass.coe_mul, map_mul])
  map_zero' := Q.map_val_injective (by rw [map_taylorFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := Q.map_val_injective (by rw [map_taylorFun, map_add, map_taylorFun, map_taylorFun, AddMemClass.coe_add, map_add])

theorem coeff_taylorRingHom (f : Q.R) (N : Q.TaylorVar →₀ ℕ) : ((coeff N (Q.taylorRingHom f) : Q.R) : K) = coeff N (Q.τ f) := rfl

theorem taylorRingHom_algebraMap (c : Desingularization.LogResolution.primeSubfield k) : Q.taylorRingHom (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) = C (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) := by
  apply Q.map_val_injective
  rw [show Q.taylorRingHom (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) = Q.taylorFun (algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c) from rfl, map_taylorFun, map_C]
  rw [show ((algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R c : Q.R) : K) = algebraMap (Desingularization.LogResolution.primeSubfield k) K c from rfl, AlgHom.commutes,
    MvPowerSeries.algebraMap_apply]
  rfl

noncomputable def hasseDeriv (N : Q.TaylorVar →₀ ℕ) : Q.R →ₗ[Desingularization.LogResolution.primeSubfield k] Q.R where
  toFun f := coeff N (Q.taylorRingHom f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by
    rw [Algebra.smul_def, map_mul, taylorRingHom_algebraMap, coeff_C_mul, RingHom.id_apply, Algebra.smul_def]

theorem coe_hasseDeriv (N : Q.TaylorVar →₀ ℕ) (f : Q.R) : ((Q.hasseDeriv N f : Q.R) : K) = coeff N (Q.τ f) := rfl

theorem hasseDeriv_zero (f : Q.R) : Q.hasseDeriv 0 f = f := by
  apply Subtype.ext
  rw [coe_hasseDeriv, coeff_zero_eq_constantCoeff_apply, Q.h0]

theorem hasseDeriv_mul (N : Q.TaylorVar →₀ ℕ) (f g : Q.R) :
    Q.hasseDeriv N (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, Q.hasseDeriv x.1 f * Q.hasseDeriv x.2 g := by
  show coeff N (Q.taylorRingHom (f * g)) = _
  rw [map_mul, coeff_mul]
  rfl

theorem parameters_mem (j : Fin Q.L.c) : Q.L.y j ∈ Q.R := by
  have : Q.L.y j ∈ Desingularization.LogRegularModels.nonUnits Q.R := by rw [Q.L.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.1

noncomputable def coordUnit : Q.TaylorVar → Kˣ := Sum.elim Q.L.e (Sum.elim (fun j => Units.mk0 (Q.L.y j) (Q.hy j)) (fun _ => 1))

noncomputable def laurentMonomial (p : Q.TaylorVar → ℤ) : K := ((∏ i, Q.coordUnit i ^ p i : Kˣ) : K)

theorem laurentMonomial_add (p q : Q.TaylorVar → ℤ) : Q.laurentMonomial (p + q) = Q.laurentMonomial p * Q.laurentMonomial q := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero : Q.laurentMonomial 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (p : Q.TaylorVar → ℤ) : Q.laurentMonomial p ≠ 0 := Units.ne_zero _

def isYVar : Q.TaylorVar → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))
def isWVar : Q.TaylorVar → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

def IsValidExponent (p : Q.TaylorVar → ℤ) : Prop :=
  (fun i => p (Sum.inl i)) ∈ Q.L.Q ∧ (∀ j, 0 ≤ p (Sum.inr (Sum.inl j))) ∧ ∀ j, p (Sum.inr (Sum.inr j)) = 0

theorem laurentMonomial_eq_mul_prod_parameters (p : Q.TaylorVar → ℤ) : Q.laurentMonomial p =
    Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e (fun i => p (Sum.inl i)) * ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p (Sum.inr (Sum.inl j)) : Kˣ) : K) := by
  rw [laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type, Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial]
  simp only [coordUnit, Sum.elim_inl, Sum.elim_inr, one_zpow, Finset.prod_const_one, mul_one, Units.val_mul,
    Units.coe_prod]

theorem laurentMonomial_mem {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : Q.laurentMonomial p ∈ Q.R := by
  rw [laurentMonomial_eq_mul_prod_parameters]
  refine Q.R.mul_mem (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder.laurentMonomial_mem Q.L hp.1) (prod_mem fun j _ => ?_)
  rw [← Int.toNat_of_nonneg (hp.2.1 j), zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem (Q.parameters_mem j) _

theorem isValidExponent_add {p q : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (hq : Q.IsValidExponent q) : Q.IsValidExponent (p + q) :=
  ⟨Q.L.Q.add_mem hp.1 hq.1, fun j => by have := hp.2.1 j; have := hq.2.1 j; simp only [Pi.add_apply]; omega,
    fun j => by simp [hp.2.2 j, hq.2.2 j]⟩

theorem isValidExponent_zero : Q.IsValidExponent 0 := ⟨Q.L.Q.zero_mem, fun _ => le_rfl, fun _ => rfl⟩

open Classical in
noncomputable def monomial (p : Q.TaylorVar → ℤ) : Q.R := if h : Q.IsValidExponent p then ⟨Q.laurentMonomial p, Q.laurentMonomial_mem h⟩ else 0

theorem coe_monomial {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : ((Q.monomial p : Q.R) : K) = Q.laurentMonomial p := by
  simp [monomial, hp]

theorem monomial_add {p q : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (hq : Q.IsValidExponent q) : Q.monomial (p + q) = Q.monomial p * Q.monomial q := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_monomial _ (Q.isValidExponent_add hp hq), coe_monomial _ hp, coe_monomial _ hq, laurentMonomial_add]

theorem monomial_zero : Q.monomial 0 = 1 := by
  apply Subtype.ext; rw [coe_monomial _ Q.isValidExponent_zero, laurentMonomial_zero]; rfl

theorem monomial_ne_zero {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : Q.monomial p ≠ 0 := by
  intro h; apply Q.laurentMonomial_ne_zero p; rw [← coe_monomial _ hp, h]; rfl

noncomputable def rescaleWeight : Q.TaylorVar → K := Sum.elim (fun _ => 1) (Sum.elim (fun j => (Q.L.y j)⁻¹) (fun _ => 1))

noncomputable def rescaledBaseChange : MvPowerSeries Q.TaylorVar (Desingularization.LogResolution.primeSubfield k) →+* MvPowerSeries Q.TaylorVar K :=
  (rescale Q.rescaleWeight).comp (MvPowerSeries.map (algebraMap (Desingularization.LogResolution.primeSubfield k) K))

theorem map_taylor_coordUnit_of_not_isWVar (i : Q.TaylorVar) (hi : Q.isWVar i = false) :
    Units.map Q.τ.toRingHom.toMonoidHom (Q.coordUnit i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorVar K).toMonoidHom (Q.coordUnit i) * Units.map Q.rescaledBaseChange.toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.oneAddXUnit i) := by
  apply Units.ext
  simp only [Units.coe_map, Units.val_mul, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coe_oneAddXUnit, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [rescaledBaseChange, RingHom.comp_apply, map_add, map_one, map_X, map_add, map_one, rescale_X_eq_C_mul_X]
  rcases i with a | j | j
  · simp only [coordUnit, rescaleWeight, Sum.elim_inl]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.1 a]
  · simp only [coordUnit, rescaleWeight, Sum.elim_inr, Sum.elim_inl, Units.val_mk0]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.1 j, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Q.hy j)]
  · simp [isWVar] at hi

theorem taylor_laurentMonomial {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) :
    Q.τ (Q.laurentMonomial p) = C (Q.laurentMonomial p) * Q.rescaledBaseChange ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p : (MvPowerSeries Q.TaylorVar (Desingularization.LogResolution.primeSubfield k))ˣ) : MvPowerSeries Q.TaylorVar (Desingularization.LogResolution.primeSubfield k)) := by
  have hu : Units.map Q.τ.toRingHom.toMonoidHom (∏ i, Q.coordUnit i ^ p i) =
      Units.map (C : K →+* MvPowerSeries Q.TaylorVar K).toMonoidHom (∏ i, Q.coordUnit i ^ p i) *
        Units.map Q.rescaledBaseChange.toMonoidHom (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow p) := by
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.prodOneAddXZPow, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow, map_zpow, ← mul_zpow]
    by_cases hi : Q.isWVar i = false
    · rw [Q.map_taylor_coordUnit_of_not_isWVar i hi]
    · rcases i with a | j | j
      · simp [isWVar] at hi
      · simp [isWVar] at hi
      · rw [hp.2.2 j, zpow_zero, zpow_zero]
  have := congrArg Units.val hu
  rw [Units.val_mul, Units.coe_map, Units.coe_map, Units.coe_map] at this
  exact this

theorem isValidExponent_yExponent (N : Q.TaylorVar →₀ ℕ) : Q.IsValidExponent (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have : (fun i => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N (Sum.inl i)) = 0 := by funext i; simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]
    rw [this]; exact Q.L.Q.zero_mem
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]

theorem laurentMonomial_yExponent_mul_prod_rescaleWeight (N : Q.TaylorVar →₀ ℕ) : Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * (N.prod fun s e => Q.rescaleWeight s ^ e) = 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), laurentMonomial, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rcases i with a | j | j
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, rescaleWeight]
  · simp only [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, rescaleWeight, coordUnit, Sum.elim_inr, Sum.elim_inl, if_true, Units.val_mk0, zpow_natCast, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Q.hy j))
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, rescaleWeight, coordUnit]

theorem monomial_mul_hasseDeriv_monomial {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (N : Q.TaylorVar →₀ ℕ) :
    Q.monomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * Q.hasseDeriv N (Q.monomial p) = algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * Q.monomial p := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_hasseDeriv, coe_monomial _ (Q.isValidExponent_yExponent N), coe_monomial _ hp, taylor_laurentMonomial _ hp,
    coeff_C_mul, rescaledBaseChange, RingHom.comp_apply, coeff_rescale, coeff_map]
  rw [show ((algebraMap (Desingularization.LogResolution.primeSubfield k) Q.R (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) : Q.R) : K) = algebraMap (Desingularization.LogResolution.primeSubfield k) K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) from rfl]
  have := Q.laurentMonomial_yExponent_mul_prod_rescaleWeight N
  calc Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * (Q.laurentMonomial p * ((N.prod fun s e => Q.rescaleWeight s ^ e) * algebraMap (Desingularization.LogResolution.primeSubfield k) K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N)))
      = (Q.laurentMonomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar N) * (N.prod fun s e => Q.rescaleWeight s ^ e)) * (algebraMap (Desingularization.LogResolution.primeSubfield k) K (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N) * Q.laurentMonomial p) := by
        ring
    _ = _ := by rw [this, one_mul]

theorem coeffProdOneAddXZPow_eq_zero_of_isWVar {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) (N : Q.TaylorVar →₀ ℕ) (hN : ∃ i, Q.isWVar i = true ∧ N i ≠ 0) :
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p N : Desingularization.LogResolution.primeSubfield k) = 0 := by
  obtain ⟨i, hi, hNi⟩ := hN
  rcases i with a | j | j
  · simp [isWVar] at hi
  · simp [isWVar] at hi
  · exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_eq_zero p _ (hp.2.2 j) N hNi

theorem isValidExponent_single (i : Q.TaylorVar) (hi : Q.isYVar i = true) : Q.IsValidExponent (Pi.single i 1) := by
  rcases i with a | j | j
  · simp [isYVar] at hi
  · refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
    · have : (fun i' => (Pi.single (Sum.inr (Sum.inl j)) (1 : ℤ) : Q.TaylorVar → ℤ) (Sum.inl i')) = 0 := by
        funext i'; simp
      rw [this]; exact Q.L.Q.zero_mem
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · simp
  · simp [isYVar] at hi

noncomputable def yExponent (p : Q.TaylorVar → ℤ) : Q.TaylorVar →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if Q.isYVar i then (p i).toNat else 0)

theorem yExponent_eq_ite_isYVar {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) : Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p) = fun i => if Q.isYVar i then p i else 0 := by
  funext i
  rcases i with a | j | j
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]
  · simp only [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar, yExponent, Sum.elim_inr, Sum.elim_inl, if_true]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, if_true]
    exact Int.toNat_of_nonneg (hp.2.1 j)
  · simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent, isYVar]

theorem yExponent_spec {p : Q.TaylorVar → ℤ} (hp : Q.IsValidExponent p) :
    Q.IsValidExponent (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) ∧ (∀ i, Q.isYVar i = true → (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) i = 0) ∧
    Q.hasseDeriv (Q.yExponent p) (Q.monomial p) = Q.monomial (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) ∧
    p = Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p) + (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) := by
  have hv : Q.IsValidExponent (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) := by
    rw [yExponent_eq_ite_isYVar _ hp]
    refine ⟨?_, fun j => ?_, fun j => ?_⟩
    · have : (fun i => (p - fun i => if Q.isYVar i = true then p i else 0) (Sum.inl i)) = fun i => p (Sum.inl i) := by
        funext i; simp [isYVar]
      rw [this]; exact hp.1
    · simp [isYVar]
    · simp [isYVar, hp.2.2 j]
  refine ⟨hv, fun i hi => by rw [yExponent_eq_ite_isYVar _ hp]; simp [hi], ?_, by abel⟩
  have hd := Q.monomial_mul_hasseDeriv_monomial hp (Q.yExponent p)
  have hB : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeffProdOneAddXZPow p (Q.yExponent p) : Desingularization.LogResolution.primeSubfield k) = 1 := by
    have := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_prodOneAddXZPow_yPart_eq_one (k := Desingularization.LogResolution.primeSubfield k) Q.isYVar p (fun i hi => by
      rcases i with a | j | j
      · simp [isYVar] at hi
      · exact hp.2.1 j
      · simp [isYVar] at hi)
    exact this
  rw [hB, map_one, one_mul] at hd
  have hsum : Q.monomial p = Q.monomial (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) * Q.monomial (p - Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.yExponent Q.isYVar (Q.yExponent p)) := by
    rw [← Q.monomial_add (Q.isValidExponent_yExponent _) hv]; congr 1; abel
  apply mul_left_cancel₀ (Q.monomial_ne_zero (Q.isValidExponent_yExponent (Q.yExponent p)))
  rw [hd]
  exact hsum

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder
