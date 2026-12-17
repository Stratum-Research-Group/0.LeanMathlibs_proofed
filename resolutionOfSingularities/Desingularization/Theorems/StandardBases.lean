import Desingularization.Statements

open AlgebraicGeometry

universe u

namespace Desingularization

theorem semistableReductionPowerSeries_of_residueCharP (h : SemistableReductionResidueCharP.{u}) :
    SemistableReductionPowerSeries.{u} := by
  intro p _ k _ _
  refine h p (PowerSeries k) ?_
  have hp : (p : PowerSeries k) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := k)) p, CharP.cast_eq_zero, map_zero]
  rw [hp]
  exact Ideal.zero_mem _

theorem semistableReductionWittVectors_of_residueCharP (h : SemistableReductionResidueCharP.{u}) :
    SemistableReductionWittVectors.{u} := by
  intro p _ k _ _ _
  refine h p (WittVector p k) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h0 := hu.map (WittVector.constantCoeff (p := p) (R := k))
  rw [map_natCast, CharP.cast_eq_zero] at h0
  exact not_isUnit_zero h0

theorem semistableReductionPadicIntegers_of_residueCharP (h : SemistableReductionResidueCharP.{0}) :
    SemistableReductionPadicIntegers := by
  intro p _
  exact h p ℤ_[p] PadicInt.p_nonunit

theorem semistableReductionNumberField_of_residueCharP (h : SemistableReductionResidueCharP.{u}) :
    SemistableReductionNumberField.{u} := by
  intro K _ _ P _ hP
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (NumberField.RingOfIntegers K) hP (Localization.AtPrime P)
  obtain ⟨p, hp, hpP⟩ : ∃ p : ℕ, p.Prime ∧ (p : NumberField.RingOfIntegers K) ∈ P := by
    set Q := P.comap (algebraMap ℤ (NumberField.RingOfIntegers K))
    have hQ : Q ≠ ⊥ := Ideal.under_ne_bot ℤ hP
    have hg := Submodule.IsPrincipal.prime_generator_of_isPrime Q hQ
    refine ⟨(Submodule.IsPrincipal.generator Q).natAbs, Int.prime_iff_natAbs_prime.1 hg, ?_⟩
    have hmem : ((Submodule.IsPrincipal.generator Q).natAbs : ℤ) ∈ Q := by
      obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl (Submodule.IsPrincipal.generator Q))
      rw [hc]
      exact Ideal.mul_mem_right _ _ (Submodule.IsPrincipal.generator_mem Q)
    have := Ideal.mem_comap.1 hmem
    rwa [map_natCast] at this
  have : Fact p.Prime := ⟨hp⟩
  refine h p (Localization.AtPrime P) ?_
  rw [← map_natCast (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime P)) p]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).2 hpP

theorem semistableReductionTheorem_of (hp : SemistableReductionResidueCharP.{u})
    (h0 : SemistableReductionResidueCharZero.{u}) : SemistableReductionTheorem.{u} := by
  intro O _ _ _
  set κ := IsLocalRing.ResidueField O
  by_cases hc : ringChar κ = 0
  · have : CharP κ 0 := hc ▸ ringChar.charP κ
    exact h0 O (CharP.charP_to_charZero κ)
  · have hprime : (ringChar κ).Prime :=
      (CharP.char_is_prime_or_zero κ (ringChar κ)).resolve_right hc
    have : Fact (ringChar κ).Prime := ⟨hprime⟩
    refine hp (ringChar κ) O ?_
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar

end Desingularization
