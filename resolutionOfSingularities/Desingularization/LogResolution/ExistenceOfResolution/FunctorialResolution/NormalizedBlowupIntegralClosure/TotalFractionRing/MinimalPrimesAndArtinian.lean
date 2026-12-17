import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.ArtinianReducedFractionRing
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.MinimalPrimesAndArtinian
universe u

section

open scoped nonZeroDivisors

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.mem_minimalPrimes_of_disjoint_nonZeroDivisors {A : Type*} [CommRing A] [IsReduced A] [IsNoetherianRing A]
    (p : Ideal A) [hp : p.IsPrime] (hd : Disjoint (A⁰ : Set A) p) : p ∈ minimalPrimes A := by
  classical
  have hsub : (p : Set A) ⊆ ⋃ P ∈ minimalPrimes A, ((id P : Ideal A) : Set A) := by
    intro x hx
    have hx' : x ∉ A⁰ := fun h => Set.disjoint_left.mp hd h hx
    rw [mem_nonZeroDivisors_iff_right] at hx'
    push Not at hx'
    obtain ⟨y, hxy, hy⟩ := hx'
    have hP : ∃ P ∈ minimalPrimes A, y ∉ P := by
      by_contra h
      push Not at h
      apply hy
      have hmem : y ∈ sInf (minimalPrimes A) := Submodule.mem_sInf.mpr h
      rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
      obtain ⟨n, hn⟩ := hmem
      exact IsReduced.eq_zero y ⟨n, by simpa using hn⟩
    obtain ⟨P, hPm, hyP⟩ := hP
    have h0 : y * x ∈ P := by rw [hxy]; exact P.zero_mem
    have hx2 : x ∈ P := ((Ideal.minimalPrimes_isPrime hPm).mem_or_mem h0).resolve_left hyP
    exact Set.mem_biUnion hPm hx2
  obtain ⟨P, hPm, hle⟩ := (Ideal.subset_union_prime_finite (minimalPrimes.finite_of_isNoetherianRing A)
    (f := id) (⊥ : Ideal A) (⊥ : Ideal A)
    (fun i hi _ _ => Ideal.minimalPrimes_isPrime hi) (I := p)).1 hsub
  have hle' : P ≤ p := hPm.2 ⟨hp, bot_le⟩ hle
  have : P = p := le_antisymm hle' hle
  exact this ▸ hPm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.isArtinianRing_and_isReduced_fractionRing : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.FractionRingArtinianReduced.{u} := by
  intro A _ _ _
  refine ⟨?_, inferInstanceAs (IsReduced (Localization A⁰))⟩
  have : IsNoetherianRing (FractionRing A) := inferInstanceAs (IsNoetherianRing (Localization A⁰))
  have key : ∀ J : Ideal (FractionRing A), J.IsPrime →
      J.comap (algebraMap A (FractionRing A)) ∈ minimalPrimes A := fun J hJ => by
    have h := (IsLocalization.isPrime_iff_isPrime_disjoint A⁰ (FractionRing A) J).1 hJ
    have := h.1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.mem_minimalPrimes_of_disjoint_nonZeroDivisors _ h.2
  have : Ring.KrullDimLE 0 (FractionRing A) := Ring.KrullDimLE.mk₀ fun q hq => by
    obtain ⟨m, hm, hqm⟩ := q.exists_le_maximal hq.ne_top
    have h1 := key q hq
    have h2 := key m hm.isPrime
    have hle : q.comap (algebraMap A (FractionRing A)) ≤ m.comap (algebraMap A (FractionRing A)) :=
      Ideal.comap_mono hqm
    have heq : m.comap (algebraMap A (FractionRing A)) = q.comap (algebraMap A (FractionRing A)) :=
      le_antisymm (h2.2 h1.1 hle) hle
    have hmq : m = q := by
      rw [← IsLocalization.map_under A⁰ (FractionRing A) m,
        ← IsLocalization.map_under A⁰ (FractionRing A) q]
      exact congrArg (Ideal.map (algebraMap A (FractionRing A))) heq
    exact hmq ▸ hm
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.MinimalPrimesAndArtinian
