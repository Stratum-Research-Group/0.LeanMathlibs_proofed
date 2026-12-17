import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdicCompletionQuotientPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KrullDimOfMaximalIdealMap
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

open IsLocalRing AdicCompletion

universe u

section
variable {R O : Type u} [CommRing R] [CommRing O] [IsLocalRing R] [IsLocalRing O] [IsNoetherianRing O]
  (φ : R →+* O) [IsLocalHom φ] (happ : ∀ o : O, ∃ x : R, φ x - o ∈ maximalIdeal O ^ 2)
include happ

theorem exists_mem_pow_sub_mem_pow_succ (k : ℕ) (o : O) (ho : o ∈ maximalIdeal O ^ k) :
    ∃ x ∈ maximalIdeal R ^ k, o - φ x ∈ maximalIdeal O ^ (k + 1) := by
  have hmax := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialMaximalIdeal.map_maximalIdeal_eq φ happ
  rw [← hmax, ← Ideal.map_pow] at ho
  refine Submodule.span_induction
    (p := fun o _ => ∃ x ∈ maximalIdeal R ^ k, o - φ x ∈ maximalIdeal O ^ (k + 1))
    ?_ ?_ ?_ ?_ ho
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [sub_self]; exact zero_mem _⟩
  · exact ⟨0, zero_mem _, by rw [_root_.map_zero, sub_zero]; exact zero_mem _⟩
  · rintro o₁ o₂ _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
    refine ⟨x₁ + x₂, add_mem hx₁ hx₂, ?_⟩
    have := add_mem h₁ h₂
    rw [map_add]
    convert this using 1
    ring
  · rintro c o hom ⟨x, hx, h⟩
    obtain ⟨y, hy⟩ := happ c
    have hy1 : φ y - c ∈ maximalIdeal O := Ideal.pow_le_self two_ne_zero hy
    have ho' : o ∈ maximalIdeal O ^ k := by rwa [← hmax, ← Ideal.map_pow]
    refine ⟨y * x, Ideal.mul_mem_left _ _ hx, ?_⟩
    have e1 : c • o - φ (y * x) = -((φ y - c) * o) + φ y * (o - φ x) := by
      rw [smul_eq_mul, map_mul]
      ring
    rw [e1]
    refine add_mem (neg_mem ?_) (Ideal.mul_mem_left _ _ h)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hy1 ho'

theorem exists_sub_mem_maximalIdeal_pow (k : ℕ) (o : O) : ∃ x : R, o - φ x ∈ maximalIdeal O ^ k := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨x', -, hx'⟩ := exists_mem_pow_sub_mem_pow_succ φ happ k _ hx
    refine ⟨x + x', ?_⟩
    rw [map_add]
    convert hx' using 1
    ring

theorem mem_maximalIdeal_pow_of_flat (hf : φ.Flat) (k : ℕ) (x : R) (hx : φ x ∈ maximalIdeal O ^ k) :
    x ∈ maximalIdeal R ^ k := by
  have hmax := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialMaximalIdeal.map_maximalIdeal_eq φ happ
  rw [← hmax, ← Ideal.map_pow] at hx
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialIdealExpansion.mem_of_map_mem_map_of_flat φ hf _ hx

end

theorem mem_maximalIdeal_pow_of_eval_eq_zero {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] (n : ℕ)
    (x : AdicCompletion (maximalIdeal O) O) (hx : evalₐ (maximalIdeal O) n x = 0) :
    x ∈ maximalIdeal (AdicCompletion (maximalIdeal O) O) ^ n := by
  have h1 : x ∈ ((maximalIdeal O) ^ n • ⊤ : Submodule O (AdicCompletion (maximalIdeal O) O)) := by
    rw [pow_smul_top_eq_ker_eval (maximalIdeal O).fg_of_isNoetherianRing, LinearMap.mem_ker,
      ← factor_evalₐ_eq_eval (maximalIdeal O) x (le_of_eq (by rw [smul_eq_mul, Ideal.mul_top])),
      hx, _root_.map_zero]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h1
  rwa [maximalIdeal_eq_map, ← Ideal.map_pow]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus
