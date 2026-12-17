import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BoundaryMonoidUnits
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma nonUnitsIn_eq_spanIn_of_span_eq_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] {ι : Type*} (g : ι → R)
    (h : Ideal.span (Set.range g) = maximalIdeal R) : nonUnitsIn R = spanIn R (Set.range (fun i => (g i : K))) := by
  have e : Set.range (fun i => (g i : K)) = Subtype.val '' Set.range g := by
    rw [← Set.range_comp]; rfl
  rw [e, ToricExtensionRegularity.spanIn_image_eq, h]
  ext w
  constructor
  · intro hw
    exact ⟨⟨w, hw.1⟩, (ToricExtensionRegularity.mem_maximalIdeal_iff_mem_nonUnitsIn (chartAxioms_of_isNoetherianRing k) _).2 hw, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (ToricExtensionRegularity.mem_maximalIdeal_iff_mem_nonUnitsIn (chartAxioms_of_isNoetherianRing k) r).1 hr

lemma prod_chartUnits_zpow_mem_spanIn_and_exists_pow {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (a₀ : Fin C.r → ℤ)
    (ha₀ : a₀ ∈ C.Q) (hord : ∀ a ∈ C.Q, ∃ n : ℕ, n • a₀ - a ∈ C.Q) :
    ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ spanIn R {∏ i, C.boundaryEquation i} ∧
      ∃ M : ℕ, (∏ i, C.boundaryEquation i) ^ M ∈ spanIn R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} := by
  have hnn := (hS a₀).1 ha₀
  set b : Fin C.r → ℕ := fun i => (a₀ i).toNat with hbdef
  have hb : a₀ = fun i => ((b i : ℕ) : ℤ) := funext fun i => (Int.toNat_of_nonneg (hnn i)).symm
  have hb1 : ∀ i, 1 ≤ b i := by
    intro i
    obtain ⟨n, hn⟩ := hord _ (MonomialDegreeIdeal.single_mem_monoid C hS i)
    have h := (hS _).1 hn i
    have h' : (n • a₀ - (Pi.single i (1 : ℤ) : Fin C.r → ℤ)) i = (n : ℤ) * a₀ i - 1 := by
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
    rw [h'] at h
    have : 1 ≤ a₀ i := by
      by_contra hlt
      push Not at hlt
      have : a₀ i = 0 := le_antisymm (by omega) (hnn i)
      rw [this, mul_zero] at h
      omega
    simp only [hbdef]
    omega
  have hE : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = ∏ i, C.boundaryEquation i ^ b i := by
    rw [hb, MonomialDegreeIdeal.coe_prod_chartUnits_zpow]; rfl
  have hxR := MonomialDegreeIdeal.boundaryEquation_mem C hS
  rw [hE]
  refine ⟨mem_spanIn_singleton_iff.2 ⟨∏ i, C.boundaryEquation i ^ (b i - 1), Subalgebra.prod_mem _ fun i _ => pow_mem (hxR i) _, ?_⟩,
    ∑ i, b i, mem_spanIn_singleton_iff.2 ⟨∏ i, C.boundaryEquation i ^ (∑ j, b j - b i), Subalgebra.prod_mem _ fun i _ => pow_mem (hxR i) _, ?_⟩⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_sub_one_mul (by have := hb1 i; omega)]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_sub_mul_pow]
    exact Finset.single_le_sum (f := b) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
