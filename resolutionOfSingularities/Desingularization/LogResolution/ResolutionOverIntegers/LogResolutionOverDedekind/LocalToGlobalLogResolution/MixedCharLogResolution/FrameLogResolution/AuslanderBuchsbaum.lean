import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AuslanderBuchsbaumPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocallyPrincipalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProjectiveDimensionOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NagataCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularOfFiniteProjectiveDimension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal

namespace AuslanderBuchsbaum

open IsLocalRing CategoryTheory

theorem uniqueFactorizationMonoid_of_forall_ringKrullDim_lt (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R] [IsDomain R]
    (IH : ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsRegularRing S] [IsDomain S],
      ringKrullDim S < ringKrullDim R → UniqueFactorizationMonoid S) :
    UniqueFactorizationMonoid R := by
  classical
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  by_cases hsq : maximalIdeal R ≤ maximalIdeal R ^ 2
  · have hbot := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.maximalIdeal_eq_bot_of_le_sq R hsq
    refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun I hI hIp => ?_
    exact absurd (le_bot_iff.mp (hbot ▸ le_maximalIdeal hIp.ne_top)) hI
  obtain ⟨x, hxm, hx2⟩ : ∃ x, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 := by
    by_contra hc
    push Not at hc
    exact hsq fun y hy => hc y hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (Ideal.zero_mem _)
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton hxm
  have : IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hxm hx2
  have hprime : Prime x := by
    have hdom : IsDomain (R ⧸ Ideal.span ({x} : Set R)) := inferInstance
    have hP : (Ideal.span ({x} : Set R)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
    exact (Ideal.span_singleton_prime hx0).mp hP
  refine uniqueFactorizationMonoid_of_prime_of_map_away R x hprime ?_
  intro P hP hxP a ha hmin
  have := hP
  have hpd := hasProjectiveDimensionLT_of_isRegularLocalRing R (ModuleCat.of R P)
  obtain ⟨k, hk⟩ := exists_hasFiniteFreeResolution_of_hasProjectiveDimensionLT (P : Type u) _ hpd
  have : IsDomain (Localization.Away x) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hk' := hasFiniteFreeResolution_map (Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0) (Localization.Away x) P hk
  have H : ∀ q : Ideal R, q.IsPrime → x ∉ q → ∃ p ∈ P, ∃ s ∉ q, ∀ y ∈ P, s * y ∈ Ideal.span {p} := by
    intro q hq hxq
    have := hq
    have hqm : q ≠ maximalIdeal R := fun h => hxq (h ▸ hxm)
    have := isRegularRing_localization_atPrime R q
    exact exists_local_generator_of_mem_minimalPrimes P q a ha hmin (IH _ (ringKrullDim_localization_lt R q hqm))
  have haP : a ∈ P := hmin.1.2 (Ideal.mem_span_singleton_self a)
  have hne : P.map (algebraMap R (Localization.Away x)) ≠ ⊥ := by
    intro h
    have h0 : algebraMap R (Localization.Away x) a = 0 := by
      rw [← Ideal.mem_bot, ← h]
      exact Ideal.mem_map_of_mem _ haP
    exact ha ((IsLocalization.injective (Localization.Away x)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)) (h0.trans (map_zero _).symm))
  obtain ⟨p', hp'⟩ := exists_eq_span_of_locallyPrincipal _ hne k hk' (locallyPrincipal_map_away x P H)
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) p'
  refine ⟨p, ?_⟩
  rw [hp']
  show Ideal.span {IsLocalization.mk' (Localization.Away x) p s} = _
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  have hu : IsUnit (IsLocalization.mk' (Localization.Away x) (1 : R) s) :=
    IsUnit.of_mul_eq_one (algebraMap R (Localization.Away x) (s : R))
      (by rw [IsLocalization.mk'_spec, map_one])
  exact Ideal.span_singleton_mul_right_unit hu _

theorem uniqueFactorizationMonoid_of_ringKrullDim_le : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R]
    [IsDomain R], ringKrullDim R ≤ n → UniqueFactorizationMonoid R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ _ _ h
    refine uniqueFactorizationMonoid_of_forall_ringKrullDim_lt R fun S _ _ _ _ hS => ?_
    exfalso
    have hlt : ringKrullDim S < 0 := lt_of_lt_of_le hS (by exact_mod_cast h)
    exact absurd hlt (not_lt.mpr ringKrullDim_nonneg_of_nontrivial)
  | succ n IH =>
    intro R _ _ _ _ h
    refine uniqueFactorizationMonoid_of_forall_ringKrullDim_lt R fun S _ _ _ _ hS => IH S ?_
    have hlt : ringKrullDim S < ((n : ℕ) : WithBot ℕ∞) + 1 := by
      have h2 := lt_of_lt_of_le hS h
      push_cast at h2
      exact h2
    exact ENat.WithBot.lt_add_one_iff.mp hlt

end AuslanderBuchsbaum

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

theorem localRegularRingsAreUFD : LocalRegularRingsAreUFD.{u} := by
  intro R _ _ _
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  refine ⟨inferInstance, fun {_} => ?_⟩
  have hfin : ringKrullDim R ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal R
  exact uniqueFactorizationMonoid_of_ringKrullDim_le _ R hfin

theorem regularLocalRingsAreUFD : RegularLocalRingsAreUFD.{u} := by
  intro R _ _
  have : IsRegularRing R := isRegularRing_of_isRegularLocalRing R
  exact localRegularRingsAreUFD R

theorem isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ ∀ [IsDomain R], UniqueFactorizationMonoid R :=
  regularLocalRingsAreUFD

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal
