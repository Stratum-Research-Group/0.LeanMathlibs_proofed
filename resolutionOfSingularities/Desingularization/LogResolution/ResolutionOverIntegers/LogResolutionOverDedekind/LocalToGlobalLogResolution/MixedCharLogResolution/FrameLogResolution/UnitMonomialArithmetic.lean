import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K}

theorem isUnitIn_mul {u v : K} (hu : IsUnitIn R u) (hv : IsUnitIn R v) : IsUnitIn R (u * v) := by
  refine ⟨R.mul_mem hu.1 hv.1, mul_ne_zero hu.2.1 hv.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hu.2.2 hv.2.2

theorem isUnitIn_inv {u : K} (hu : IsUnitIn R u) : IsUnitIn R u⁻¹ := by
  refine ⟨hu.2.2, inv_ne_zero hu.2.1, ?_⟩
  rw [inv_inv]
  exact hu.1

theorem isUnitIn_one : IsUnitIn R 1 := by
  refine ⟨R.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact R.one_mem

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  simp [zpow_add]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (m : ℕ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  induction m with
  | zero => simp [unitMonomial_zero]
  | succ m ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem monomial_add {r : ℕ} (x : Fin r → K) (a b : Fin r → ℕ) : monomial x (a + b) = monomial x a * monomial x b := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  congr 1
  funext i
  simp [pow_add]

theorem monomial_zero {r : ℕ} (x : Fin r → K) : monomial x 0 = 1 := by simp [monomial]

theorem monomial_single {r : ℕ} (x : Fin r → K) (i : Fin r) : monomial x (Pi.single i 1) = x i := by
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem eq_sub_single_add_single {r : ℕ} {c : Fin r → ℕ} {i : Fin r} (hci : c i ≠ 0) : c = (c - Pi.single i 1) + Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne h]
    omega

theorem mul_mem_spanIn {x z : K} {T : Set K} (hx : x ∈ R) (hz : z ∈ spanIn R T) : x * z ∈ spanIn R T :=
  Submodule.smul_mem _ (⟨x, hx⟩ : R) hz

theorem eq_of_mul_unitMonomial_eq {πR : Set K} (C : LogCoordinates R πR) {b b' : Fin C.r → ℤ} (hb : b ∈ C.Q) (hb' : b' ∈ C.Q) {u u' : K}
    (hu : IsUnitIn R u) (hu' : IsUnitIn R u') (h : u * unitMonomial C.e b = u' * unitMonomial C.e b') : b = b' := by
  refine C.inj b hb b' hb' (u⁻¹ * u') (isUnitIn_mul (isUnitIn_inv hu) hu') ?_
  show unitMonomial C.e b = u⁻¹ * u' * unitMonomial C.e b'
  rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]

theorem subset_radicalIn_unitMonomial {πR : Set K} (C : LogCoordinates R πR) (hπR : πR ⊆ R) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    πR ⊆ radicalIn R {unitMonomial C.e a} := by
  intro f hf
  obtain ⟨a₀, -, hn, hrad⟩ := C.bdry
  have hfr : f ∈ radicalIn R πR := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr
  obtain ⟨hfR, n, hn'⟩ := hfr
  obtain ⟨m, hm⟩ := hn a ha
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn'
  have hmR : unitMonomial C.e (m • a₀ - a) ∈ R := C.mem _ hm
  have hc' : (c : K) * unitMonomial C.e a₀ = f ^ n := hc
  refine ⟨hfR, n * m, Submodule.mem_span_singleton.2 ⟨c ^ m * ⟨_, hmR⟩, ?_⟩⟩
  have e1 : unitMonomial C.e a₀ ^ m = unitMonomial C.e (m • a₀ - a) * unitMonomial C.e a := by
    rw [← unitMonomial_add, sub_add_cancel, unitMonomial_nsmul]
  show ((c ^ m * ⟨_, hmR⟩ : R) : K) * unitMonomial C.e a = f ^ (n * m)
  rw [pow_mul, ← hc', mul_pow, e1]
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  ring

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal
