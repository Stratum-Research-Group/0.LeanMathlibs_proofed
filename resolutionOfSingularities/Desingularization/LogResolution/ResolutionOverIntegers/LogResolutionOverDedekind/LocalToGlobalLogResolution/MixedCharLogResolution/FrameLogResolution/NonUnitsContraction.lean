import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonUnitsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_or_inv_mem_of_isDVRSubalgebra {O : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := hO.1

def nonUnitsContraction {R O : Subalgebra k K} (hRO : R ≤ O) (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : Ideal R where
  carrier := {x | (x : K) ∈ nonUnitsIn O}
  add_mem' := fun {x y} hx hy => by
    show ((x + y : R) : K) ∈ nonUnitsIn O
    push_cast; exact add_mem_nonUnitsIn hv hx hy
  zero_mem' := by
    show ((0 : R) : K) ∈ nonUnitsIn O
    exact ⟨zero_mem _, fun h => h.2.1 (by simp)⟩
  smul_mem' := fun c x hx => by
    show ((c * x : R) : K) ∈ nonUnitsIn O
    push_cast; exact mul_mem_nonUnitsIn (hRO c.2) hx

theorem mem_nonUnitsContraction_iff {R O : Subalgebra k K} (hRO : R ≤ O) (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (x : R) :
    x ∈ nonUnitsContraction hRO hv ↔ (x : K) ∈ nonUnitsIn O := Iff.rfl

theorem nonUnitsContraction_isPrime {R O : Subalgebra k K} (hRO : R ≤ O) (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (nonUnitsContraction hRO hv).IsPrime := by
  refine ⟨fun hT => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : R) ∈ nonUnitsContraction hRO hv := hT ▸ Submodule.mem_top
    exact h1.2 (show IsUnitIn O ((1 : R) : K) from ⟨one_mem _, by simp, by simp⟩)
  · by_contra h
    push Not at h
    have hx : IsUnitIn O (x : K) := by
      by_contra hx; exact h.1 ⟨hRO x.2, hx⟩
    have hy : IsUnitIn O (y : K) := by
      by_contra hy; exact h.2 ⟨hRO y.2, hy⟩
    have hxy' : ((x * y : R) : K) ∈ nonUnitsIn O := hxy
    exact hxy'.2 (by have := isUnitIn_mul hx hy; simpa using this)

theorem nonUnitsContraction_mem_minimalPrimes {A R O : Subalgebra k K} (hAR : A ≤ R) (hRO : R ≤ O) (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O)
    (hOs : O ∈ spec A) {w : K} (hw : w ∈ R) (hw0 : w ≠ 0) (hwO : w ∈ nonUnitsIn O) :
    nonUnitsContraction hRO (mem_or_inv_mem_of_isDVRSubalgebra hO) ∈ (Ideal.span {(⟨w, hw⟩ : R)}).minimalPrimes := by
  have hpr := nonUnitsContraction_isPrime hRO (mem_or_inv_mem_of_isDVRSubalgebra hO)
  rw [Ideal.minimalPrimes, Set.mem_ofPred_eq, Ideal.IsMinimalPrime, minimal_iff]
  refine ⟨⟨hpr, ?_⟩, fun P' hP' hle => le_antisymm ?_ hle⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hwO
  intro x hx
  by_cases hx0 : (x : K) = 0
  · rw [show x = 0 from Subtype.ext hx0]; exact zero_mem _
  obtain ⟨m, hm⟩ := exists_pow_div_mem_of_isDVRSubalgebra hO hx (hRO hw) hw0
  obtain ⟨P'', hP'', rfl⟩ := hOs
  obtain ⟨a, s, hs, he⟩ := (mem_localizationAt_iff hP'').1 hm
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem hs
  have heq : (⟨(s : K), hAR s.2⟩ : R) * x ^ m = ⟨(a : K), hAR a.2⟩ * ⟨w, hw⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    field_simp at he
    rw [mul_comm]; linear_combination he
  have hw' : (⟨w, hw⟩ : R) ∈ P' := hP'.2 (Ideal.mem_span_singleton_self _)
  have hmem : (⟨(s : K), hAR s.2⟩ : R) * x ^ m ∈ P' := heq ▸ Ideal.mul_mem_left _ _ hw'
  rcases hP'.1.mem_or_mem hmem with h | h
  · exact absurd (isUnitIn_localizationAt_of_not_mem hs) (hle h).2
  · exact hP'.1.mem_of_pow_mem m h

theorem false_of_common_nonUnitsIn_subset_minimalPrime {A R : Subalgebra k K} [IsNoetherianRing R] (hAR : A ≤ R) {u w : K} (hu : u ∈ R) (hw : w ∈ R)
    (hw0 : w ≠ 0) (T : Set (Subalgebra k K)) (hT : ∀ O ∈ T, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ O ∈ spec A ∧ R ≤ O ∧ w ∈ nonUnitsIn O ∧ u ∉ nonUnitsIn O)
    (q : Ideal R) (hq : q ∈ (Ideal.span {(⟨u, hu⟩ : R)}).minimalPrimes)
    (hrest : ∀ x : R, (∀ O ∈ T, (x : K) ∈ nonUnitsIn O) → x ∈ q) : False := by
  classical
  have hqp : q.IsPrime := hq.1.1
  let J : Ideal R := Ideal.span {(⟨w, hw⟩ : R)}
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  let M' : Set (Ideal R) := {P | P ∈ J.minimalPrimes ∧ ∃ O, ∃ h : O ∈ T, P = nonUnitsContraction (hT O h).2.2.1 (mem_or_inv_mem_of_isDVRSubalgebra (hT O h).1)}
  have hM'fin : M'.Finite := hfin.subset fun P hP => hP.1
  have hinf : hM'fin.toFinset.inf id ≤ q := by
    intro x hx
    apply hrest
    intro O hO
    have hmem : nonUnitsContraction (hT O hO).2.2.1 (mem_or_inv_mem_of_isDVRSubalgebra (hT O hO).1) ∈ hM'fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨nonUnitsContraction_mem_minimalPrimes hAR _ (hT O hO).1 (hT O hO).2.1 hw hw0 (hT O hO).2.2.2.1, O, hO, rfl⟩
    exact Finset.inf_le (f := id) hmem hx
  obtain ⟨P, hPs, hPq⟩ := (Ideal.IsPrime.inf_le' hqp).1 hinf
  rw [Set.Finite.mem_toFinset] at hPs
  obtain ⟨hPmin, O, hO, rfl⟩ := hPs
  set P := nonUnitsContraction (hT O hO).2.2.1 (mem_or_inv_mem_of_isDVRSubalgebra (hT O hO).1)
  have hPp : P.IsPrime := nonUnitsContraction_isPrime _ _
  have hPq' : P = q := by
    by_contra hne
    have hlt : P < q := lt_of_le_of_ne hPq hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq
    have hP0 : P ≠ ⊥ := by
      intro h
      have : (⟨w, hw⟩ : R) ∈ P := (hT O hO).2.2.2.1
      rw [h, Ideal.mem_bot] at this
      exact hw0 (congrArg Subtype.val this)
    have h3 : P.height ≠ 0 := fun h => hP0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
    have h4 : 1 ≤ P.height := Order.one_le_iff_ne_zero.2 h3
    have h5 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add_left h4 1) (le_trans h1 h2)
    exact absurd h5 (by decide)
  have huq : (⟨u, hu⟩ : R) ∈ q := hq.1.2 (Ideal.mem_span_singleton_self _)
  rw [← hPq'] at huq
  exact (hT O hO).2.2.2.2 huq

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
