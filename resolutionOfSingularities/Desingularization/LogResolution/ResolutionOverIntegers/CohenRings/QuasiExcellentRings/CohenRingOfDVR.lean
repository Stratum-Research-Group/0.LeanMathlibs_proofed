import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureHypotheses
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem exists_eq_pow_mul_unit {T : Type u} [CommRing T] [IsLocalRing T] {π : T}
    (hm : maximalIdeal T = Ideal.span {π}) (hH : IsHausdorff (maximalIdeal T) T) {x : T} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : T, IsUnit u ∧ x = π ^ n * u := by
  classical
  have hex : ∃ n : ℕ, x ∉ (maximalIdeal T) ^ n := by
    by_contra h
    push Not at h
    apply hx
    refine IsHausdorff.haus hH x fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact h n
  have hn : x ∉ maximalIdeal T ^ Nat.find hex := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hn
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hxk : x ∈ maximalIdeal T ^ k := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at this
    exact this
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, hu⟩ := hxk
  refine ⟨k, u, ?_, by rw [← hu, mul_comm]⟩
  by_contra hu'
  apply hn
  have hum : u ∈ maximalIdeal T := (IsLocalRing.mem_maximalIdeal u).2 hu'
  rw [hm, Ideal.mem_span_singleton'] at hum
  obtain ⟨c, hc⟩ := hum
  rw [hk, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨c, by rw [← hu, ← hc, pow_succ]; ring⟩

theorem isDiscreteValuationRing_of_maximalIdeal_eq_span {T : Type u} [CommRing T] [IsLocalRing T] {π : T}
    (hm : maximalIdeal T = Ideal.span {π}) (hH : IsHausdorff (maximalIdeal T) T) (hπ : ∀ n : ℕ, π ^ n ≠ 0) :
    ∃ _ : IsDomain T, IsDiscreteValuationRing T := by
  have : NoZeroDivisors T := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨a, u, hu, rfl⟩ := exists_eq_pow_mul_unit hm hH h.1
    obtain ⟨b, w, hw, rfl⟩ := exists_eq_pow_mul_unit hm hH h.2
    apply hπ (a + b)
    have : π ^ (a + b) * (u * w) = 0 := by rw [← hxy]; ring
    exact (hu.mul hw).mul_left_eq_zero.1 this⟩
  have hd : IsDomain T := NoZeroDivisors.to_isDomain T
  have hπm : π ∈ maximalIdeal T := hm ▸ Ideal.mem_span_singleton_self π
  have hirr : Irreducible π := by
    refine ⟨fun h => (IsLocalRing.mem_maximalIdeal _).1 hπm h, fun a b hab => ?_⟩
    by_contra h
    push Not at h
    have ha : a ∈ maximalIdeal T := (IsLocalRing.mem_maximalIdeal a).2 h.1
    have hb : b ∈ maximalIdeal T := (IsLocalRing.mem_maximalIdeal b).2 h.2
    rw [hm, Ideal.mem_span_singleton'] at ha hb
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    have h1 : π * (1 - c * d * π) = 0 := by
      have : π * (c * d * π) = π := by
        calc π * (c * d * π) = c * π * (d * π) := by ring
          _ = π := hab.symm
      rw [mul_sub, mul_one, this, sub_self]
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact hπ 1 (by simpa using h0)
    · exact (IsLocalRing.mem_maximalIdeal _).1 hπm
        (IsUnit.of_mul_eq_one (c * d) (by rw [mul_comm]; exact (sub_eq_zero.1 h0).symm))
  refine ⟨hd, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨π, hirr, fun {x} hx => ?_⟩⟩
  obtain ⟨n, u, hu, rfl⟩ := exists_eq_pow_mul_unit hm hH hx
  exact ⟨n, hu.unit, rfl⟩

theorem exists_isCohenRing_adicCompletion_of_dvr (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (hm : maximalIdeal R = Ideal.span {(p : R)}) (e : ResidueField R ≃+* κ) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O), IsCohenRing p κ O := by
  have hmC : maximalIdeal (AdicCompletion (maximalIdeal R) R) =
      Ideal.span {((p : ℕ) : AdicCompletion (maximalIdeal R) R)} := by
    rw [AdicCompletion.maximalIdeal_eq_map, hm, Ideal.map_span, Set.image_singleton, map_natCast]
  have hH : IsHausdorff (maximalIdeal (AdicCompletion (maximalIdeal R) R))
      (AdicCompletion (maximalIdeal R) R) := inferInstance
  have hπ : ∀ n : ℕ, ((p : ℕ) : AdicCompletion (maximalIdeal R) R) ^ n ≠ 0 := by
    intro n h
    have h1 := congrArg (AdicCompletion.evalₐ (maximalIdeal R) (n + 1)) h
    rw [map_zero, ← map_natCast (algebraMap R (AdicCompletion (maximalIdeal R) R)), ← map_pow,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of,
      Ideal.Quotient.eq_zero_iff_mem, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨c, hc⟩ := h1
    have hp0 : ((p : ℕ) : R) ^ n ≠ 0 := by
      intro h0
      have : maximalIdeal R = ⊥ := by
        rw [hm, Ideal.span_singleton_eq_bot]
        exact pow_eq_zero_iff'.1 h0 |>.1
      exact IsDiscreteValuationRing.not_a_field R this
    have h2 : ((p : ℕ) : R) ^ n * (c * (p : R)) = ((p : ℕ) : R) ^ n * 1 := by
      calc ((p : ℕ) : R) ^ n * (c * (p : R)) = c * ((p : ℕ) : R) ^ (n + 1) := by ring
        _ = ((p : ℕ) : R) ^ n * 1 := by rw [hc, mul_one]
    have h3 := mul_left_cancel₀ hp0 h2
    have hpm : ((p : ℕ) : R) ∈ maximalIdeal R := hm ▸ Ideal.mem_span_singleton_self _
    exact (IsLocalRing.mem_maximalIdeal _).1 hpm (IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact h3))
  obtain ⟨hd, hdvr⟩ := isDiscreteValuationRing_of_maximalIdeal_eq_span hmC hH hπ
  refine ⟨AdicCompletion (maximalIdeal R) R, inferInstance, hd, hdvr, ⟨hmC, inferInstance, ⟨?_⟩⟩⟩
  exact (RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective R)).symm.trans e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing
