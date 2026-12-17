import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.QuotientCompletion
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

namespace CompletionBaseChange

theorem isNoetherianRing_and_isRegularLocalRing_of_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (h : IsNoetherianRing R ∧ ∀ (Q : Ideal R) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) :
    IsNoetherianRing R' ∧ ∀ (Q : Ideal R') [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) := by
  have := h.1
  refine ⟨isNoetherianRing_of_ringEquiv R e, fun Q _ => ?_⟩
  have := h.2 (Q.comap e)
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (Q.comap e)) (Localization.AtPrime Q) e (e.map_primeCompl_comap_eq Q))

theorem intermediateField_top_fg_of_ringEquiv {k₁ k₂ K : Type u} [Field k₁] [Field k₂] [Field K] [Algebra k₁ K] [Algebra k₂ K]
    (e : k₁ ≃+* k₂) (he : ∀ x, algebraMap k₂ K (e x) = algebraMap k₁ K x)
    (h : (⊤ : IntermediateField k₁ K).FG) : (⊤ : IntermediateField k₂ K).FG := by
  obtain ⟨S, hS⟩ := h
  have hr : Set.range (algebraMap k₂ K) = Set.range (algebraMap k₁ K) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, by rw [← he, e.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, he x⟩
  refine ⟨S, IntermediateField.toSubfield_injective ?_⟩
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield, hr,
    ← IntermediateField.adjoin_toSubfield, hS, IntermediateField.top_toSubfield]

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
  (hs : Function.Surjective (algebraMap A A')) (P : Ideal A') [P.IsPrime]

noncomputable def residueFieldComapEquiv : (P.comap (algebraMap A A')).ResidueField ≃+* P.ResidueField :=
  RingEquiv.ofBijective (Ideal.ResidueField.map (P.comap (algebraMap A A')) P (algebraMap A A') rfl)
    (RingHom.SurjectiveOnStalks.residueFieldMap_bijective (RingHom.surjectiveOnStalks_of_surjective hs) _ _ rfl)

theorem residueFieldComapEquiv_algebraMap (a : A) :
    residueFieldComapEquiv hs P (algebraMap A (P.comap (algebraMap A A')).ResidueField a) =
      algebraMap A' P.ResidueField (algebraMap A A' a) :=
  Ideal.ResidueField.map_algebraMap _ _ _ rfl a

end CompletionBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.CompletionBaseChange in
theorem isGeometricallyRegularFiber_iff_of_surjective {A A' : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing A'] [IsLocalRing A'] [Algebra A A'] (hs : Function.Surjective (algebraMap A A'))
    (P : Ideal A') [P.IsPrime] :
    IsGeometricallyRegularFiber A' (CohenStructureAndGRings.LocalCompletion A') P ↔ IsGeometricallyRegularFiber A (CohenStructureAndGRings.LocalCompletion A) (P.comap (algebraMap A A')) := by
  constructor
  · intro h K _ _ _ _ hFG
    letI : Algebra P.ResidueField K :=
      ((algebraMap (P.comap (algebraMap A A')).ResidueField K).comp
        ((residueFieldComapEquiv hs P).symm : P.ResidueField →+* _)).toAlgebra
    letI : Algebra A' K := ((algebraMap P.ResidueField K).comp (algebraMap A' P.ResidueField)).toAlgebra
    have : IsScalarTower A' P.ResidueField K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower A A' K := IsScalarTower.of_algebraMap_eq (fun a => by
      change _ = algebraMap (P.comap (algebraMap A A')).ResidueField K
        ((residueFieldComapEquiv hs P).symm (algebraMap A' P.ResidueField (algebraMap A A' a)))
      rw [← residueFieldComapEquiv_algebraMap hs P a, RingEquiv.symm_apply_apply,
        ← IsScalarTower.algebraMap_apply])
    have hFG' : (⊤ : IntermediateField P.ResidueField K).FG :=
      intermediateField_top_fg_of_ringEquiv (residueFieldComapEquiv hs P) (fun x => by
        change algebraMap _ K ((residueFieldComapEquiv hs P).symm (residueFieldComapEquiv hs P x)) = _
        rw [RingEquiv.symm_apply_apply]) hFG
    exact isNoetherianRing_and_isRegularLocalRing_of_ringEquiv (completionTensorBaseChangeEquiv hs K) (h K hFG')
  · intro h K _ _ _ _ hFG
    letI : Algebra (P.comap (algebraMap A A')).ResidueField K :=
      ((algebraMap P.ResidueField K).comp (residueFieldComapEquiv hs P : _ →+* P.ResidueField)).toAlgebra
    letI : Algebra A K := ((algebraMap A' K).comp (algebraMap A A')).toAlgebra
    have : IsScalarTower A A' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower A (P.comap (algebraMap A A')).ResidueField K :=
      IsScalarTower.of_algebraMap_eq (fun a => by
        change algebraMap A' K (algebraMap A A' a) = algebraMap P.ResidueField K
          (residueFieldComapEquiv hs P (algebraMap A _ a))
        rw [residueFieldComapEquiv_algebraMap hs P a]
        exact IsScalarTower.algebraMap_apply A' P.ResidueField K _)
    have hFG' : (⊤ : IntermediateField (P.comap (algebraMap A A')).ResidueField K).FG :=
      intermediateField_top_fg_of_ringEquiv (residueFieldComapEquiv hs P).symm (fun x => by
        change algebraMap P.ResidueField K (residueFieldComapEquiv hs P ((residueFieldComapEquiv hs P).symm x)) = _
        rw [RingEquiv.apply_symm_apply]) hFG
    exact isNoetherianRing_and_isRegularLocalRing_of_ringEquiv (completionTensorBaseChangeEquiv hs K).symm (h K hFG')

theorem formalFiberGeometricallyRegularQuotientIff : FormalFiberGeometricallyRegularQuotientIff.{u} := by
  intro A _ _ _ I _ P _
  exact isGeometricallyRegularFiber_iff_of_surjective (A' := A ⧸ I) Ideal.Quotient.mk_surjective P

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
