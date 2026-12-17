import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.RegularRings
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfQuotientSpanSingleton
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.StalkLocalizations
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.exists_stalk_ringEquiv_localization {Y : Scheme.{u}} [IsAffine Y] (P : PrimeSpectrum Γ(Y, ⊤)) :
    ∃ e : Y.presheaf.stalk ((isAffineOpen_top Y).fromSpec P) ≃+* Localization.AtPrime P.asIdeal,
      ∀ s : Γ(Y, ⊤), e (Y.presheaf.germ ⊤ _ trivial s) = algebraMap _ _ s := by
  have hp : (isAffineOpen_top Y).fromSpec P ∈ (⊤ : Y.Opens) := trivial
  let _ : Algebra Γ(Y, ⊤) (Y.presheaf.stalk ((isAffineOpen_top Y).fromSpec P)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨(isAffineOpen_top Y).fromSpec P, hp⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk ((isAffineOpen_top Y).fromSpec P)) P.asIdeal :=
    (isAffineOpen_top Y).isLocalization_stalk' P hp
  refine ⟨(IsLocalization.algEquiv P.asIdeal.primeCompl _
    (Localization.AtPrime P.asIdeal)).toRingEquiv, fun s => ?_⟩
  exact (IsLocalization.algEquiv P.asIdeal.primeCompl _ (Localization.AtPrime P.asIdeal)).commutes s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_mem_maximalIdeal_iff {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (x : R) :
    e x ∈ maximalIdeal S ↔ x ∈ maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff]
  exact not_congr (isUnit_map_iff e x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.maximalIdeal_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) :
    (maximalIdeal R).map e = maximalIdeal S := by
  ext y
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_mem_maximalIdeal_iff e x).mpr hx
  · intro hy
    exact ⟨e.symm y, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_mem_maximalIdeal_iff e _).mp (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_not_mem_maximalIdeal_sq {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S)
    {x : R} (hx : x ∉ maximalIdeal R ^ 2) : e x ∉ maximalIdeal S ^ 2 := by
  intro h
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.maximalIdeal_map_ringEquiv e, ← Ideal.map_pow, Ideal.mem_map_of_equiv] at h
  obtain ⟨z, hz, hze⟩ := h
  rw [e.injective hze] at hz
  exact hx hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isSMulRegular_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R}
    (hx : IsSMulRegular R x) :
    IsSMulRegular S (e x) := by
  intro a b hab
  have h : x * e.symm a = x * e.symm b := by
    apply e.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    exact hab
  have := hx h
  simpa using congrArg e this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.nonempty_localization_quotient_ringEquiv {A : Type*} [CommRing A] (T : A) (P : Ideal A) [P.IsPrime]
    (Q : Ideal (A ⧸ Ideal.span {T}))
    [Q.IsPrime] (hPQ : Q.comap (Ideal.Quotient.mk _) = P) :
    Nonempty (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) T} ≃+*
      Localization.AtPrime Q) := by
  subst hPQ
  set P := Q.comap (Ideal.Quotient.mk (Ideal.span {T}))
  set L := Localization.AtPrime P
  set t := algebraMap A L T
  let φ : A ⧸ Ideal.span {T} →+* L ⧸ Ideal.span {t} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap A L)) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t))
  let _ : Algebra (A ⧸ Ideal.span {T}) (L ⧸ Ideal.span {t}) := φ.toAlgebra
  have hl : IsLocalization (P.primeCompl.map (Ideal.Quotient.mk (Ideal.span {T})))
      (L ⧸ Ideal.span {t}) := by
    refine IsLocalization.of_surjective (M := P.primeCompl) (S := L) (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective ?_ ?_
    · ext a
      rfl
    · rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.map_primeCompl_mk] at hl
  exact ⟨(IsLocalization.algEquiv Q.primeCompl (L ⧸ Ideal.span {t})
    (Localization.AtPrime Q)).toRingEquiv⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.StalkLocalizations
