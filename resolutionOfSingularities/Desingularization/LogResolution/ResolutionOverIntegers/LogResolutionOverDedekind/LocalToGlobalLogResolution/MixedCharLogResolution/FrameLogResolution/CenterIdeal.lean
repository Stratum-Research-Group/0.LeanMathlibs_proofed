import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LabelledSncCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PowDivisibilityBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonUnitsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

section
variable {T : Type u} [CommRing T] [IsLocalRing T]

theorem eq_span_singleton_of_le_of_ne_bot [IsNoetherianRing T] {P : Ideal T} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {x : T}
    (hxm : x ∈ maximalIdeal T) (hle : P ≤ Ideal.span {x}) : P = Ideal.span {x} := by
  by_contra hne
  have hxP : x ∉ P := fun h => hne (le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 h))
  have key : P ≤ (maximalIdeal T) • P := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (hle ha)
    have hb : b ∈ P := (hP.mem_or_mem ha).resolve_right hxP
    rw [mul_comm]
    exact Submodule.smul_mem_smul hxm hb
  exact hP0 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal T) P (IsNoetherian.noetherian P) key
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))

theorem prod_mem_radical_span_unit_mul_prod_pow {r : ℕ} (e : Fin r → T) (c : Tˣ) (na : Fin r → ℕ) (s : Finset (Fin r))
    (hs : ∀ k ∉ s, na k = 0) : ∏ k ∈ s, e k ∈ (Ideal.span {(c : T) * ∏ k, e k ^ na k}).radical := by
  refine ⟨∑ k, na k, ?_⟩
  rw [Ideal.mem_span_singleton]
  have h1 : ∏ k, e k ^ na k = ∏ k ∈ s, e k ^ na k :=
    (Finset.prod_subset (Finset.subset_univ s) (fun k _ hk => by rw [hs k hk, pow_zero])).symm
  rw [h1, ← Finset.prod_pow]
  apply Units.mul_left_dvd.2
  apply Finset.prod_dvd_prod_of_dvd
  intro k _
  exact pow_dvd_pow _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))

theorem dvd_unit_mul_prod_pow_of_ne_zero {r : ℕ} (e : Fin r → T) (c : Tˣ) (na : Fin r → ℕ) {k : Fin r} (hk : na k ≠ 0) :
    e k ∣ (c : T) * ∏ l, e l ^ na l :=
  dvd_mul_of_dvd_right ((dvd_pow_self _ hk).trans (Finset.dvd_prod_of_mem (fun l => e l ^ na l) (Finset.mem_univ k))) _

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_nonUnitsIn {S : Subalgebra k K} {a t : K} (ha : a ∈ S) (ht : t ∈ nonUnitsIn S) : a * t ∈ nonUnitsIn S := by
  refine ⟨mul_mem ha ht.1, fun hu => ht.2 ⟨ht.1, fun h0 => hu.2.1 (by rw [h0, mul_zero]), ?_⟩⟩
  have ha0 : a ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
  have e : t⁻¹ = a * (a * t)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [e]
  exact mul_mem ha hu.2.2

theorem isUnitIn_mul {S : Subalgebra k K} {a b : K} (ha : IsUnitIn S a) (hb : IsUnitIn S b) : IsUnitIn S (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

def centerIdeal (T S : Subalgebra k K) (hv : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) (hTS : T ≤ S) : Ideal T where
  carrier := {t | (t : K) ∈ nonUnitsIn S}
  add_mem' := fun {a b} ha hb => by
    show ((a : K) + b) ∈ nonUnitsIn S
    exact SplitToricChart.add_mem_nonUnitsIn hv ha hb
  zero_mem' := ⟨zero_mem _, fun h => h.2.1 rfl⟩
  smul_mem' := fun c t ht => by
    show ((c : K) * t) ∈ nonUnitsIn S
    exact mul_mem_nonUnitsIn (hTS c.2) ht

theorem centerIdeal_isPrime (T S : Subalgebra k K) (hv : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) (hTS : T ≤ S) :
    (centerIdeal T S hv hTS).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : T) ∈ centerIdeal T S hv hTS := h ▸ Submodule.mem_top
    exact h1.2 ⟨one_mem _, by simp, by simpa using one_mem S⟩
  · by_contra hn
    push Not at hn
    have hua : IsUnitIn S (a : K) := by
      by_contra h; exact hn.1 ⟨hTS a.2, h⟩
    have hub : IsUnitIn S (b : K) := by
      by_contra h; exact hn.2 ⟨hTS b.2, h⟩
    exact hab.2 (isUnitIn_mul hua hub)

theorem spanIn_subset_radicalIn_of_mem_radical (R : Subalgebra k K) (f : R) (G : Set K)
    (hG : ∀ g ∈ G, ∃ z : R, (z : K) = g ∧ z ∈ (Ideal.span {f}).radical) : spanIn R G ⊆ radicalIn R {(f : K)} := by
  intro x hx
  have hle : Submodule.span R G ≤ Submodule.map (Algebra.linearMap R K) (Ideal.span {f}).radical :=
    Submodule.span_le.2 (fun g hg => by
      obtain ⟨z, rfl, hz⟩ := hG g hg
      exact ⟨z, hz, rfl⟩)
  obtain ⟨z, hz, rfl⟩ := hle hx
  obtain ⟨n, hn⟩ := hz
  refine ⟨z.2, n, ?_⟩
  have h1 := (MonomialDegreeIdeal.coe_mem_spanIn_iff (k := k) ({f} : Set R) (z ^ n)).2 hn
  rw [Set.image_singleton] at h1
  simpa using h1

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates
