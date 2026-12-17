import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.RegularRings
section

open IsLocalRing

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_of_isLocalization {R : Type*} [CommRing R] [IsRegularRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] : IsRegularRing S := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  rw [isRegularRing_iff]
  intro p hp
  have : IsLocalization.AtPrime (Localization.AtPrime p) (p.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime p) p
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (p.comap (algebraMap R S)).primeCompl
    (Localization.AtPrime (p.comap (algebraMap R S))) (Localization.AtPrime p)).toRingEquiv

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_localization_away_X {R : Type*} [CommRing R] [IsRegularRing R] :
    IsRegularRing (Localization.Away (Polynomial.X : Polynomial R)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.map_primeCompl_mk {A : Type*} [CommRing A] (I : Ideal A) (Q : Ideal (A ⧸ I)) [Q.IsPrime] :
    (Q.comap (Ideal.Quotient.mk I)).primeCompl.map (Ideal.Quotient.mk I) = Q.primeCompl := by
  ext z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  constructor
  · rintro ⟨a', ha', he⟩
    change Ideal.Quotient.mk I a' = Ideal.Quotient.mk I a at he
    change Ideal.Quotient.mk I a ∉ Q
    rw [← he]
    exact ha'
  · intro h
    exact ⟨a, h, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_quotient_span_singleton {A : Type*} [CommRing A] [IsNoetherianRing A] (T : A)
    (h : ∀ (P : Ideal A) [P.IsPrime], T ∈ P → IsRegularLocalRing (Localization.AtPrime P) ∧
      algebraMap A (Localization.AtPrime P) T ∉ maximalIdeal (Localization.AtPrime P) ^ 2) :
    IsRegularRing (A ⧸ Ideal.span {T}) := by
  rw [isRegularRing_iff]
  intro Q hQ
  set P := Q.comap (Ideal.Quotient.mk (Ideal.span {T}))
  have hTP : T ∈ P := by
    change Ideal.Quotient.mk _ T ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self T)]
    exact Q.zero_mem
  obtain ⟨hreg, hsq⟩ := h P hTP
  set L := Localization.AtPrime P
  set t := algebraMap A L T
  have htm : t ∈ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hTP
  have hloc : IsLocalRing (L ⧸ Ideal.span {t}) := by
    have hle : Ideal.span {t} ≤ maximalIdeal L := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htm)
    have hne : Ideal.span {t} ≠ ⊤ := fun e => (maximalIdeal.isMaximal L).ne_top (top_le_iff.mp (e ▸ hle))
    have : Nontrivial (L ⧸ Ideal.span {t}) := Ideal.Quotient.nontrivial_iff.mpr hne
    exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hq : IsRegularLocalRing (L ⧸ Ideal.span {t}) := _root_.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton htm hsq
  let φ : A ⧸ Ideal.span {T} →+* L ⧸ Ideal.span {t} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap A L)) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t))
  let _ : Algebra (A ⧸ Ideal.span {T}) (L ⧸ Ideal.span {t}) := φ.toAlgebra
  have hl : IsLocalization (P.primeCompl.map (Ideal.Quotient.mk (Ideal.span {T}))) (L ⧸ Ideal.span {t}) := by
    refine IsLocalization.of_surjective (M := P.primeCompl) (S := L) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective ?_ ?_
    · ext a
      rfl
    · rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.map_primeCompl_mk] at hl
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (L ⧸ Ideal.span {t}) (Localization.AtPrime Q)).toRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.RegularRings
