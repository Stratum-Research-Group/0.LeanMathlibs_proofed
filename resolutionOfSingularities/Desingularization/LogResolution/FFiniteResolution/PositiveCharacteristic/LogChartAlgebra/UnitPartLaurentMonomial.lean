import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DivisorOfMonomial
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapMonomialDivisors
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapAtPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace UnitParts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomial e (Pi.single i 1) = e i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

noncomputable def unitPart {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    MvPowerSeries σ K := C ((laurentMonomial e a)⁻¹) * τ (laurentMonomial e a)

theorem unitPart_add {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitPart τ e (a + b) = unitPart τ e a * unitPart τ e b := by
  unfold unitPart
  rw [laurentMonomial_add, map_mul, mul_inv, map_mul]; ring

theorem unitPart_zero {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) : unitPart τ e 0 = 1 := by
  unfold unitPart; simp [laurentMonomial_zero]

theorem constantCoeff_unitPart {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) {r : ℕ}
    (e : Fin r → Kˣ) (a : Fin r → ℤ) : constantCoeff (unitPart τ e a) = 1 := by
  unfold unitPart; rw [map_mul, constantCoeff_C, h0]; exact inv_mul_cancel₀ (laurentMonomial_ne_zero e a)

theorem map_laurentMonomial {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    τ (laurentMonomial e a) = C (laurentMonomial e a) * unitPart τ e a := by
  unfold unitPart; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (laurentMonomial_ne_zero e a), map_one, one_mul]

theorem hasCoeffsIn_one {σ : Type} (R : Subalgebra k K) : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_one]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem hasCoeffsIn_unitPart_of_closure_eq_top {σ : Type} (R : Subalgebra k K) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) {r : ℕ} (e : Fin r → Kˣ) (S : Set (Fin r → ℤ))
    (hS : AddSubgroup.closure S = ⊤) (h : ∀ a ∈ S, HasCoeffsIn (R : Set K) (unitPart τ e a)) (a : Fin r → ℤ) :
    HasCoeffsIn (R : Set K) (unitPart τ e a) := by
  let G : AddSubgroup (Fin r → ℤ) :=
    { carrier := {a | HasCoeffsIn (R : Set K) (unitPart τ e a)}
      zero_mem' := by simp only [Set.mem_ofPred_eq, unitPart_zero]; exact hasCoeffsIn_one R
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, unitPart_add] at *; exact CoefficientLifts.hasCoeffsIn_mul R ha hb
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        refine TaylorRescaling.hasCoeffsIn_of_mul_eq R _ (unitPart τ e a) 1 ha (hasCoeffsIn_one R) ?_ ?_
        · rw [constantCoeff_unitPart τ h0]; exact isUnitIn_one R
        · rw [← unitPart_add, neg_add_cancel, unitPart_zero] }
  have h1 : AddSubgroup.closure S ≤ G := (AddSubgroup.closure_le G).mpr h
  rw [hS] at h1
  exact h1 (AddSubgroup.mem_top a)

theorem closure_range_single_eq_top (r : ℕ) :
    AddSubgroup.closure (Set.range fun i : Fin r => (Pi.single i 1 : Fin r → ℤ)) = ⊤ := by
  rw [eq_top_iff]; intro a _
  rw [← Finset.univ_sum_single a]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have : (Pi.single i (a i) : Fin r → ℤ) = (a i) • (Pi.single i 1 : Fin r → ℤ) := by
    ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
  rw [this]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

theorem hasCoeffsIn_C_inv_mul {σ : Type} (R : Subalgebra k K) {m : K} (hm : m ≠ 0) {F : MvPowerSeries σ K}
    (h : HasCoeffsIn (spanIn R {m}) F) : HasCoeffsIn (R : Set K) (C m⁻¹ * F) := by
  intro d
  rw [coeff_C_mul]
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (h d)
  rw [← hx, Subalgebra.smul_def, smul_eq_mul, mul_comm (x : K), ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  exact x.2

theorem hasCoeffsIn_C_mul {σ : Type} (R : Subalgebra k K) (g : K) {F : MvPowerSeries σ K}
    (h : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (spanIn R {g}) (C g * F) := by
  intro d
  rw [coeff_C_mul]
  refine Submodule.mem_span_singleton.mpr ⟨⟨coeff d F, h d⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]

end UnitParts
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
