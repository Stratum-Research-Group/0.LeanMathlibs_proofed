import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

def HasTraceGeometry {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH] (T : Subalgebra k KH) {m : ℕ}
    (tr : Fin m → Set (Subalgebra k KH)) (πT : T) (fT : Fin m → T) : Prop :=
  ∀ i, (∀ P : Ideal T, P.IsPrime → fT i ∈ P →
      πT ∈ P ∨ ∃ S ∈ tr i, T ≤ S ∧ ∀ t : T, (t : KH) ∈ nonUnitsIn S → t ∈ P) ∧
    (∀ j, ∀ S ∈ tr j, T ≤ S → ((fT i : KH) ∈ nonUnitsIn S ↔ j = i)) ∧
    (∀ S ∈ tr i, T ≤ S → ∀ a ∈ nonUnitsIn S, ∀ b ∈ nonUnitsIn S, (fT i : KH) ≠ a * b)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH]

theorem exists_mem_trace_nonUnitsIn_iff_dvd {T : Subalgebra k KH} [IsLocalRing T] [IsNoetherianRing T] {m : ℕ}
    (tr : Fin m → Set (Subalgebra k KH)) (hdvr : ∀ i, ∀ S ∈ tr i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra S)
    (hsub : ∀ i, {O | O ∈ tr i ∧ T ≤ O}.Subsingleton) {x : T} (hxpr : (Ideal.span {x}).IsPrime)
    (hxm : x ∈ maximalIdeal T) (hI : ∀ t : T, (t : KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T → x ∣ t)
    (hI0 : ∃ t0 : T, t0 ≠ 0 ∧ (t0 : KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T) :
    ∃ i, ∃ S ∈ tr i, T ≤ S ∧ ∀ t : T, ((t : KH) ∈ nonUnitsIn S ↔ x ∣ t) := by
  classical
  let s := Finset.univ.filter (fun i => ∃ S ∈ tr i, T ≤ S)
  have hch : ∀ i ∈ s, ∃ S, S ∈ tr i ∧ T ≤ S := fun i hi => by
    obtain ⟨S, hS, hTS⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨S, hS, hTS⟩
  choose! Sf hSf using hch
  let g : Fin m → Ideal T := fun i =>
    if hi : i ∈ s then centerIdeal T (Sf i) (hdvr i _ (hSf i hi).1).1 (hSf i hi).2 else ⊤
  have hIS : ∀ i (hi : i ∈ s), ∀ t : T, (t : KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal tr T →
      (t : KH) ∈ nonUnitsIn (Sf i) :=
    fun i hi t ht => ht.2 (Sf i) (Set.mem_iUnion.2 ⟨i, (hSf i hi).1⟩) (hSf i hi).2
  have hinf : s.inf g ≤ Ideal.span {x} := by
    intro t ht
    rw [Ideal.mem_span_singleton]
    apply hI
    refine ⟨t.2, fun O hO hTO => ?_⟩
    obtain ⟨i, hOi⟩ := Set.mem_iUnion.1 hO
    have his : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, O, hOi, hTO⟩
    have hOeq : O = Sf i := hsub i ⟨hOi, hTO⟩ ⟨(hSf i his).1, (hSf i his).2⟩
    have h1 := (Finset.inf_le his : s.inf g ≤ g i) ht
    simp only [g, dif_pos his] at h1
    rw [hOeq]
    exact h1
  obtain ⟨i, his, hgi⟩ := (Ideal.IsPrime.inf_le' hxpr).1 hinf
  simp only [g, dif_pos his] at hgi
  obtain ⟨t0, ht0, ht0I⟩ := hI0
  have hg0 : centerIdeal T (Sf i) (hdvr i _ (hSf i his).1).1 (hSf i his).2 ≠ ⊥ := by
    intro h
    have h1 : t0 ∈ centerIdeal T (Sf i) (hdvr i _ (hSf i his).1).1 (hSf i his).2 := hIS i his t0 ht0I
    rw [h] at h1
    exact ht0 ((Submodule.mem_bot _).1 h1)
  have heq := eq_span_singleton_of_le_of_ne_bot (centerIdeal_isPrime T (Sf i) _ _) hg0 hxm hgi
  refine ⟨i, Sf i, (hSf i his).1, (hSf i his).2, fun t => ?_⟩
  rw [← Ideal.mem_span_singleton, ← heq]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates
