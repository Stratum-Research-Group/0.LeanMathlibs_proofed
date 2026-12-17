import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianCondition
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Equiv
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {A : Type u} [CommRing A]

noncomputable def powerSeriesCoeffDer (d : IntDerivation A) : IntDerivation (PowerSeries A) :=
  ⟨{ toFun := fun f => PowerSeries.mk fun k => d.1 (PowerSeries.coeff k f)
     map_zero' := by ext k; simp
     map_add' := fun f g => by ext k; simp },
   fun a b => by
     ext k
     simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, map_add]
     rw [mul_comm b, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum,
       ← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun p _ => ?_
     simp only [PowerSeries.coeff_mk, d.2]
     ring⟩

noncomputable def powerSeriesDerivative : IntDerivation (PowerSeries A) := derOfDerivation (PowerSeries.derivative (R := A))

theorem coeff_powerSeriesCoeffDer (d : IntDerivation A) (f : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k ((powerSeriesCoeffDer d).1 f) = d.1 (PowerSeries.coeff k f) := by
  simp [powerSeriesCoeffDer]

theorem powerSeriesDerivative_apply (f : PowerSeries A) : (powerSeriesDerivative (A := A)).1 f = PowerSeries.derivative (R := A) f := rfl

theorem powerSeriesCoeffDer_coe (d : IntDerivation A) (p : Polynomial A) :
    (powerSeriesCoeffDer d).1 (p : PowerSeries A) = ((polynomialCoeffDer d).1 p : PowerSeries A) := by
  ext k
  rw [coeff_powerSeriesCoeffDer, Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_polynomialCoeffDer]

theorem powerSeriesDerivative_coe (p : Polynomial A) :
    (powerSeriesDerivative (A := A)).1 (p : PowerSeries A) = ((polynomialDerivative (R := A)).1 p : PowerSeries A) := by
  rw [powerSeriesDerivative_apply, PowerSeries.derivative_coe, polynomialDerivative_apply]

end

section
variable (κ : Type u) [Field κ]

theorem mvPowerSeriesPDeriv_apply {m : ℕ} (i : Fin m) (g : FormalPowerSeriesRing κ m) : (mvPowerSeriesPDeriv κ i).1 g = MvPowerSeries.pderiv (R := κ) i g := rfl

theorem cons_add_single_zero {m : ℕ} (k : ℕ) (x : Fin m →₀ ℕ) :
    Finsupp.cons k x + Finsupp.single 0 1 = Finsupp.cons (k + 1) x := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

theorem cons_add_single_succ {m : ℕ} (k : ℕ) (x : Fin m →₀ ℕ) (i : Fin m) :
    Finsupp.cons k x + Finsupp.single i.succ 1 = Finsupp.cons k (x + Finsupp.single i 1) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Finsupp.single_apply, Fin.succ_inj]

theorem powerSeriesDerivative_finSuccEquiv (m : ℕ) (g : MvPowerSeries (Fin (m+1)) κ) :
    (powerSeriesDerivative (A := FormalPowerSeriesRing κ m)).1 (MvPowerSeries.finSuccEquiv κ m g) =
      MvPowerSeries.finSuccEquiv κ m ((mvPowerSeriesPDeriv κ 0).1 g) := by
  ext k x
  rw [powerSeriesDerivative_apply, PowerSeries.coeff_derivative, MvPowerSeries.coeff_coeff_finSuccEquiv, mvPowerSeriesPDeriv_apply,
    MvPowerSeries.coeff_pderiv, cons_add_single_zero]
  have hC : ((k : FormalPowerSeriesRing κ m) + 1) = MvPowerSeries.C ((k : κ) + 1) := by simp
  rw [hC, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_coeff_finSuccEquiv]
  simp

theorem powerSeriesCoeffDer_finSuccEquiv (m : ℕ) (i : Fin m) (g : MvPowerSeries (Fin (m+1)) κ) :
    (powerSeriesCoeffDer (mvPowerSeriesPDeriv κ i)).1 (MvPowerSeries.finSuccEquiv κ m g) =
      MvPowerSeries.finSuccEquiv κ m ((mvPowerSeriesPDeriv κ i.succ).1 g) := by
  ext k x
  rw [coeff_powerSeriesCoeffDer, mvPowerSeriesPDeriv_apply, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_coeff_finSuccEquiv,
    MvPowerSeries.coeff_coeff_finSuccEquiv, mvPowerSeriesPDeriv_apply, MvPowerSeries.coeff_pderiv, cons_add_single_succ]
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
