import Mathlib
import Desingularization.FunctorialResolution.Ingredients.NormalizationProperties
universe u

namespace Desingularization.FunctorialResolution.TotalFractions

open scoped nonZeroDivisors

theorem mem_minimalPrimes_of_disjoint_nonZeroDivisors {A : Type*} [CommRing A] [IsReduced A] [IsNoetherianRing A]
    (p : Ideal A) [hp : p.IsPrime] (hd : Disjoint (A⁰ : Set A) p) : p ∈ minimalPrimes A := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hcov : (p : Set A) ⊆ ⋃ q ∈ (↑hfin.toFinset : Set (Ideal A)), ((fun r : Ideal A => r) q : Set A) := by
    intro x hx
    have hxnz : x ∉ A⁰ := fun h => Set.disjoint_left.mp hd h hx
    rw [mem_nonZeroDivisors_iff_right] at hxnz
    push Not at hxnz
    obtain ⟨y, hyx, hy0⟩ := hxnz
    have hy : y ∉ sInf ((⊥ : Ideal A).minimalPrimes) := by
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]
      simpa using hy0
    rw [Ideal.mem_sInf] at hy
    push Not at hy
    obtain ⟨q, hq, hyq⟩ := hy
    have hqp : q.IsPrime := hq.1.1
    have hxq : x ∈ q :=
      (hqp.mem_or_mem (show y * x ∈ q by rw [hyx]; exact q.zero_mem)).resolve_left hyq
    exact Set.mem_biUnion (show q ∈ (↑hfin.toFinset : Set (Ideal A)) by simpa using hq) hxq
  obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime (f := fun r : Ideal A => r) ⊥ ⊥
    (fun i hi _ _ => ((Set.Finite.mem_toFinset hfin).mp hi).1.1)).mp hcov
  have hqm : q ∈ minimalPrimes A := (Set.Finite.mem_toFinset hfin).mp hq
  have hpq' : p = q := le_antisymm hpq (hqm.2 ⟨hp, bot_le⟩ hpq)
  exact hpq' ▸ hqm

theorem total_fractions : Desingularization.FunctorialResolution.Ingredients.TotalFractionRingArtinianReduced.{u} := by
  intro A _ _ _
  refine ⟨?_, inferInstance⟩
  haveI : Ring.KrullDimLE 0 (FractionRing A) := by
    refine Ring.KrullDimLE.mk₀ fun P hP => ?_
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    have hMp := (IsLocalization.isPrime_iff_isPrime_disjoint A⁰ (FractionRing A) M).mp hM.isPrime
    have hPp := (IsLocalization.isPrime_iff_isPrime_disjoint A⁰ (FractionRing A) P).mp hP
    haveI := hMp.1
    have hmin : Ideal.under A M ∈ minimalPrimes A :=
      mem_minimalPrimes_of_disjoint_nonZeroDivisors _ hMp.2
    have hle : Ideal.under A P ≤ Ideal.under A M := Ideal.comap_mono hPM
    have hge : Ideal.under A M ≤ Ideal.under A P := hmin.2 ⟨hPp.1, bot_le⟩ hle
    have hMP : M ≤ P := by
      rw [← IsLocalization.map_under A⁰ (FractionRing A) M,
        ← IsLocalization.map_under A⁰ (FractionRing A) P]
      exact Ideal.map_mono hge
    exact le_antisymm hPM hMP ▸ hM
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

end Desingularization.FunctorialResolution.TotalFractions
