import Mathlib
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer

theorem formallyUnramified_atPrime_of_d_mem_span {P A : Type*} [CommRing P] [CommRing A] [Algebra P A] (π : A) [Module.Finite A Ω[A⁄P]]
    (hd : ∀ a : A, KaehlerDifferential.D P A a ∈ (Ideal.span {π} : Ideal A) • (⊤ : Submodule A Ω[A⁄P]))
    (Q : Ideal A) [Q.IsPrime] (hπQ : π ∈ Q) :
    ((algebraMap A (Localization.AtPrime Q)).comp (algebraMap P A)).FormallyUnramified := by
  have htop : (⊤ : Submodule A Ω[A⁄P]) ≤ Ideal.span {π} • ⊤ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [KaehlerDifferential.span_range_derivation]
    exact hd a
  obtain ⟨c, hc1, hc⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {π}) ⊤
    Module.Finite.fg_top htop
  have hcQ : c ∈ Q.primeCompl := by
    intro h
    have h1 : c - 1 ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hπQ hc1
    exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one Q).mpr (by simpa using Q.sub_mem h h1))
  rw [← IsScalarTower.algebraMap_eq, RingHom.formallyUnramified_algebraMap]
  constructor
  have hDA : ∀ a : A, KaehlerDifferential.D P (Localization.AtPrime Q) (algebraMap A _ a) = 0 := by
    intro a
    let DA : Derivation P A Ω[Localization.AtPrime Q⁄P] :=
      (KaehlerDifferential.D P (Localization.AtPrime Q)).compAlgebraMap A
    have h1 : c • DA a = 0 := by
      rw [← Derivation.liftKaehlerDifferential_comp_D DA a, ← LinearMap.map_smul, hc _ trivial, map_zero]
    have hu : IsUnit (algebraMap A (Localization.AtPrime Q) c) :=
      IsLocalization.map_units (Localization.AtPrime Q) (⟨c, hcQ⟩ : Q.primeCompl)
    rw [← algebraMap_smul (Localization.AtPrime Q) c] at h1
    exact (hu.smul_left_cancel).mp (h1.trans (smul_zero _).symm)
  have hDL : ∀ x : Localization.AtPrime Q, KaehlerDifferential.D P (Localization.AtPrime Q) x = 0 := by
    intro x
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl x
    have hu : IsUnit (algebraMap A (Localization.AtPrime Q) m) := IsLocalization.map_units _ m
    have h := congrArg (KaehlerDifferential.D P (Localization.AtPrime Q))
      (IsLocalization.mk'_spec (Localization.AtPrime Q) a m)
    simp only [Derivation.leibniz, hDA, smul_zero, zero_add] at h
    exact (hu.smul_left_cancel).mp (h.trans (smul_zero _).symm)
  have hbot : (⊤ : Submodule (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄P]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact hDL x
  refine subsingleton_of_forall_eq 0 fun w => ?_
  have hw : w ∈ (⊥ : Submodule (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄P]) :=
    hbot ▸ Submodule.mem_top
  simpa using hw

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer
