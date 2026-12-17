import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SplitChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartPointsOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FreeModuloUnitsSplitting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_isUnitIn_mul_left {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) :
    IsUnitIn R a := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have e : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [e]
  exact R.mul_mem hb h.2.2

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℤ) : IsUnitIn R (a ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]; exact isUnitIn_pow ha n
  · rw [zpow_negSucc]; exact isUnitIn_inv (isUnitIn_pow ha _)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn R (f i)) : IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn R) (fun _ _ ha hb => isUnitIn_mul ha hb) (isUnitIn_one R) h

theorem not_isUnitIn_pow_of_mem_nonUnitsIn {R : Subalgebra k K} {a : K} (ha : a ∈ nonUnitsIn R) {n : ℕ} (hn : 0 < n) :
    ¬ IsUnitIn R (a ^ n) := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at h
  exact ha.2 (isUnitIn_of_isUnitIn_mul_left ha.1 (R.pow_mem ha.1 m) h)

theorem isUnitIn_of_not_mem_nonUnitsIn {R : Subalgebra k K} {a : K} (ha : a ∈ R) (h : a ∉ nonUnitsIn R) : IsUnitIn R a := by
  by_contra h'
  exact h ⟨ha, h'⟩

variable {r : ℕ}

theorem unitMonomial_eq_prod (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a = ∏ i, ((e i : K) ^ a i) := by
  simp [unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem unitMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial_eq_prod, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (Units.ne_zero _) _ _

theorem unitMonomial_zero (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial_eq_prod]

theorem unitMonomial_single (e : Fin r → Kˣ) (j : Fin r) (n : ℤ) :
    unitMonomial e (Pi.single j n) = (e j : K) ^ n := by
  rw [unitMonomial_eq_prod, Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_apply, hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem unitMonomial_append {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (x : Fin r₁ → ℤ) (y : Fin b → ℤ) :
    unitMonomial e (Fin.append x y) =
      unitMonomial (fun i => e (Fin.castAdd b i)) x * unitMonomial (fun j => e (Fin.natAdd r₁ j)) y := by
  simp only [unitMonomial_eq_prod]
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
