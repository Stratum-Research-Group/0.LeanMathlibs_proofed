import Desingularization.CommutativeAlgebra.MonomialProjection
import Desingularization.CommutativeAlgebra.ZeroVars
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialAssociates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

structure TaylorChartData (k K : Type u) [Field k] [Field K] [Algebra k K] where
  R : Subalgebra k K
  πR : Set K
  L : Desingularization.LogRegularModels.LogCoordinates R πR
  τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K
  h0 : ∀ f, constantCoeff (τ f) = f
  hT : IsLogTranslation L 1 τ
  hK : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)
  hy : ∀ j, L.y j ≠ 0
  isU_iff : ∀ x : R, Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

abbrev TaylorVars := Fin Q.L.r ⊕ Fin Q.L.c ⊕ Fin Q.L.d

noncomputable def taylorCoeffs (f : Q.R) : MvPowerSeries Q.TaylorVars Q.R := fun N => ⟨coeff N (Q.τ f), Q.hK f f.2 N⟩

theorem map_taylorCoeffs (f : Q.R) : MvPowerSeries.map Q.R.val.toRingHom (Q.taylorCoeffs f) = Q.τ f := by
  ext N; rw [coeff_map]; rfl

theorem map_val_injective : Function.Injective (MvPowerSeries.map (σ := Q.TaylorVars) Q.R.val.toRingHom) := by
  intro F G h; ext N
  have := congrArg (coeff N) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def taylorRingHom : Q.R →+* MvPowerSeries Q.TaylorVars Q.R where
  toFun := Q.taylorCoeffs
  map_one' := Q.map_val_injective (by rw [map_taylorCoeffs, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := Q.map_val_injective (by rw [map_taylorCoeffs, map_mul, map_taylorCoeffs, map_taylorCoeffs, MulMemClass.coe_mul, map_mul])
  map_zero' := Q.map_val_injective (by rw [map_taylorCoeffs, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := Q.map_val_injective (by rw [map_taylorCoeffs, map_add, map_taylorCoeffs, map_taylorCoeffs, AddMemClass.coe_add, map_add])

theorem coe_coeff_taylorRingHom (f : Q.R) (N : Q.TaylorVars →₀ ℕ) : ((coeff N (Q.taylorRingHom f) : Q.R) : K) = coeff N (Q.τ f) := rfl

theorem taylorRingHom_algebraMap (c : k) : Q.taylorRingHom (algebraMap k Q.R c) = C (algebraMap k Q.R c) := by
  apply Q.map_val_injective
  rw [show Q.taylorRingHom (algebraMap k Q.R c) = Q.taylorCoeffs (algebraMap k Q.R c) from rfl, map_taylorCoeffs, map_C]
  rw [show ((algebraMap k Q.R c : Q.R) : K) = algebraMap k K c from rfl, AlgHom.commutes,
    MvPowerSeries.algebraMap_apply]
  rfl

noncomputable def hasseOperator (N : Q.TaylorVars →₀ ℕ) : Q.R →ₗ[k] Q.R where
  toFun f := coeff N (Q.taylorRingHom f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by
    rw [Algebra.smul_def, map_mul, taylorRingHom_algebraMap, coeff_C_mul, RingHom.id_apply, Algebra.smul_def]

theorem coe_hasseOperator (N : Q.TaylorVars →₀ ℕ) (f : Q.R) : ((Q.hasseOperator N f : Q.R) : K) = coeff N (Q.τ f) := rfl

theorem hasseOperator_zero (f : Q.R) : Q.hasseOperator 0 f = f := by
  apply Subtype.ext
  rw [coe_hasseOperator, coeff_zero_eq_constantCoeff_apply, Q.h0]

theorem hasseOperator_mul (N : Q.TaylorVars →₀ ℕ) (f g : Q.R) :
    Q.hasseOperator N (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, Q.hasseOperator x.1 f * Q.hasseOperator x.2 g := by
  show coeff N (Q.taylorRingHom (f * g)) = _
  rw [map_mul, coeff_mul]
  rfl

theorem y_mem_subalgebra (j : Fin Q.L.c) : Q.L.y j ∈ Q.R := by
  have : Q.L.y j ∈ Desingularization.LogRegularModels.nonUnits Q.R := by rw [Q.L.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.1

noncomputable def coordUnits : Q.TaylorVars → Kˣ := Sum.elim Q.L.e (Sum.elim (fun j => Units.mk0 (Q.L.y j) (Q.hy j)) (fun _ => 1))

noncomputable def laurentMonomial (p : Q.TaylorVars → ℤ) : K := ((∏ i, Q.coordUnits i ^ p i : Kˣ) : K)

theorem laurentMonomial_add (p q : Q.TaylorVars → ℤ) : Q.laurentMonomial (p + q) = Q.laurentMonomial p * Q.laurentMonomial q := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero : Q.laurentMonomial 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (p : Q.TaylorVars → ℤ) : Q.laurentMonomial p ≠ 0 := Units.ne_zero _

def isParameterVar : Q.TaylorVars → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))
def isResidueVar : Q.TaylorVars → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

def IsMonomialExponent (p : Q.TaylorVars → ℤ) : Prop :=
  (fun i => p (Sum.inl i)) ∈ Q.L.Q ∧ (∀ j, 0 ≤ p (Sum.inr (Sum.inl j))) ∧ ∀ j, p (Sum.inr (Sum.inr j)) = 0

theorem laurentMonomial_eq_mul_prod (p : Q.TaylorVars → ℤ) : Q.laurentMonomial p =
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Q.L.e (fun i => p (Sum.inl i)) * ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p (Sum.inr (Sum.inl j)) : Kˣ) : K) := by
  rw [laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  simp only [coordUnits, Sum.elim_inl, Sum.elim_inr, one_zpow, Finset.prod_const_one, mul_one, Units.val_mul,
    Units.coe_prod]

theorem laurentMonomial_mem {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) : Q.laurentMonomial p ∈ Q.R := by
  rw [laurentMonomial_eq_mul_prod]
  refine Q.R.mul_mem (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialSpanIdeals.laurentMonomial_mem Q.L hp.1) (prod_mem fun j _ => ?_)
  rw [← Int.toNat_of_nonneg (hp.2.1 j), zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem (Q.y_mem_subalgebra j) _

theorem isMonomialExponent_add {p q : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) (hq : Q.IsMonomialExponent q) : Q.IsMonomialExponent (p + q) :=
  ⟨Q.L.Q.add_mem hp.1 hq.1, fun j => by have := hp.2.1 j; have := hq.2.1 j; simp only [Pi.add_apply]; omega,
    fun j => by simp [hp.2.2 j, hq.2.2 j]⟩

theorem isMonomialExponent_zero : Q.IsMonomialExponent 0 := ⟨Q.L.Q.zero_mem, fun _ => le_rfl, fun _ => rfl⟩

open Classical in
noncomputable def monomial (p : Q.TaylorVars → ℤ) : Q.R := if h : Q.IsMonomialExponent p then ⟨Q.laurentMonomial p, Q.laurentMonomial_mem h⟩ else 0

theorem coe_monomial {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) : ((Q.monomial p : Q.R) : K) = Q.laurentMonomial p := by
  simp [monomial, hp]

theorem monomial_add {p q : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) (hq : Q.IsMonomialExponent q) : Q.monomial (p + q) = Q.monomial p * Q.monomial q := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_monomial _ (Q.isMonomialExponent_add hp hq), coe_monomial _ hp, coe_monomial _ hq, laurentMonomial_add]

theorem monomial_zero : Q.monomial 0 = 1 := by
  apply Subtype.ext; rw [coe_monomial _ Q.isMonomialExponent_zero, laurentMonomial_zero]; rfl

theorem monomial_ne_zero {p : Q.TaylorVars → ℤ} (hp : Q.IsMonomialExponent p) : Q.monomial p ≠ 0 := by
  intro h; apply Q.laurentMonomial_ne_zero p; rw [← coe_monomial _ hp, h]; rfl

end TaylorChartData
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
