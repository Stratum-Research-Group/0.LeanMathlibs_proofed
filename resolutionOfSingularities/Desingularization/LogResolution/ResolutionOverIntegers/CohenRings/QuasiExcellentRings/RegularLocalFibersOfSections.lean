import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionDescentProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IdealSheafDescentAlongCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem hasRegularLocalFibers_of_comp_algebraMap {C C' D : Type u} [CommRing C] [CommRing C'] [CommRing D]
    [Algebra C C'] (M : Submonoid C) [IsLocalization M C'] (ψ : C' →+* D)
    (h : HasRegularLocalFibers (ψ.comp (algebraMap C C'))) : HasRegularLocalFibers ψ := by
  intro Q _
  have := h Q
  have heq : (Q.comap (ψ.comp (algebraMap C C'))).map
      ((algebraMap D (Localization.AtPrime Q)).comp (ψ.comp (algebraMap C C'))) =
      (Q.comap ψ).map ((algebraMap D (Localization.AtPrime Q)).comp ψ) := by
    rw [← Ideal.comap_comap, ← RingHom.comp_assoc, ← Ideal.map_map, IsLocalization.map_under M C']
  rwa [heq] at this

theorem hasRegularLocalFibers_algebraMap_comp {C D : Type u} [CommRing C] [CommRing D] (φ : C →+* D) (q : Ideal D)
    [q.IsPrime] (h : HasRegularLocalFibers φ) : HasRegularLocalFibers ((algebraMap D (Localization.AtPrime q)).comp φ) := by
  intro Q' _
  set Q := Q'.comap (algebraMap D (Localization.AtPrime q)) with hQdef
  have : IsLocalization.AtPrime (Localization.AtPrime Q') Q :=
    IsLocalization.isLocalization_atPrime_localization_atPrime q.primeCompl Q'
  have hQ := h Q
  let e : Localization.AtPrime Q ≃ₐ[D] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q.primeCompl _ _
  refine IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv
    ((Q.comap φ).map ((algebraMap D (Localization.AtPrime Q)).comp φ))
    ((Q'.comap ((algebraMap D (Localization.AtPrime q)).comp φ)).map
      ((algebraMap (Localization.AtPrime q) (Localization.AtPrime Q')).comp
        ((algebraMap D (Localization.AtPrime q)).comp φ)))
    e.toRingEquiv ?_)
  rw [← Ideal.comap_comap, ← hQdef, Ideal.map_map]
  congr 1
  ext c
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact IsScalarTower.algebraMap_apply D (Localization.AtPrime q) (Localization.AtPrime Q') (φ c)

theorem hasRegularLocalFibers_of_ringEquiv {C D C' D' : Type u} [CommRing C] [CommRing D] [CommRing C'] [CommRing D']
    (φ : C →+* D) (φ' : C' →+* D') (e₁ : C ≃+* C') (e₂ : D ≃+* D')
    (hc : ∀ c, φ' (e₁ c) = e₂ (φ c)) (h : HasRegularLocalFibers φ') : HasRegularLocalFibers φ := by
  intro Q _
  set Q' : Ideal D' := Q.comap (e₂.symm : D' →+* D) with hQ'
  have : Q'.IsPrime := Ideal.comap_isPrime _ _
  have hQ := h Q'
  have H : Q'.primeCompl.map (e₂.symm : D' ≃+* D).toMonoidHom = Q.primeCompl := by
    ext z
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, hQ', Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz; exact ⟨e₂ z, by simpa using hz, by simp⟩
  let eL : Localization.AtPrime Q' ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q') (Localization.AtPrime Q) e₂.symm H
  have hcomap : Q'.comap φ' = (Q.comap φ).comap (e₁.symm : C' →+* C) := by
    ext c'
    obtain ⟨c, rfl⟩ := e₁.surjective c'
    simp only [Ideal.mem_comap, hQ', hc]
    simp
  refine IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv
    ((Q'.comap φ').map ((algebraMap D' (Localization.AtPrime Q')).comp φ'))
    ((Q.comap φ).map ((algebraMap D (Localization.AtPrime Q)).comp φ)) eL ?_)
  have hfun : (eL : _ →+* _).comp ((algebraMap D' (Localization.AtPrime Q')).comp φ') =
      ((algebraMap D (Localization.AtPrime Q)).comp φ).comp (e₁.symm : C' →+* C) := by
    ext c'
    obtain ⟨c, rfl⟩ := e₁.surjective c'
    simp [eL, hc]
  rw [Ideal.map_map, hfun, hcomap]
  conv_rhs => rw [← Ideal.map_map, Ideal.map_comap_of_surjective (e₁.symm : C' →+* C) e₁.symm.surjective]

theorem hasRegularLocalFibers_of_arrowIso {C D C' D' : CommRingCat.{u}} {φ : C ⟶ D} {φ' : C' ⟶ D'}
    (E : Arrow.mk φ ≅ Arrow.mk φ') (h : HasRegularLocalFibers φ'.hom) : HasRegularLocalFibers φ.hom := by
  refine hasRegularLocalFibers_of_ringEquiv _ _ (Comma.leftIso E).commRingCatIsoToRingEquiv
    (Comma.rightIso E).commRingCatIsoToRingEquiv (fun c => ?_) h
  have hw := congrArg (fun k => k.hom c) (Arrow.w E.hom)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hw
  exact hw

theorem hasRegularLocalFibers_localRingHom {R T : Type u} [CommRing R] [CommRing T] (p : Ideal R) [p.IsPrime]
    (q : Ideal T) [q.IsPrime] (f : R →+* T) (hpq : p = q.comap f) (hf : HasRegularLocalFibers f) :
    HasRegularLocalFibers (Localization.localRingHom p q f hpq) := by
  apply hasRegularLocalFibers_of_comp_algebraMap p.primeCompl
  have : (Localization.localRingHom p q f hpq).comp (algebraMap R (Localization.AtPrime p)) =
      (algebraMap T (Localization.AtPrime q)).comp f := by
    ext r; exact Localization.localRingHom_to_map p q f hpq r
  rw [this]
  exact hasRegularLocalFibers_algebraMap_comp f q hf

set_option backward.isDefEq.respectTransparency.types false in
instance instIsAffineHomPullbackFst {S' : Scheme.{u}} (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (b : S' ⟶ Spec (CommRingCat.of A)) : IsAffineHom (pullback.fst b (specMap A B)) :=
  MorphismProperty.pullback_fst _ _ inferInstance

theorem isPushout_sections_pullback_specMap {S' : Scheme.{u}} (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (b : S' ⟶ Spec (CommRingCat.of A)) (U : S'.affineOpens) :
    IsPushout (b.appLE ⊤ U.1 le_top) ((specMap A B).appLE ⊤ ⊤ le_top)
      ((pullback.fst b (specMap A B)).appLE U.1 (pullback.fst b (specMap A B) ⁻¹ᵁ U.1) le_rfl)
      ((pullback.snd b (specMap A B)).appLE ⊤ (pullback.fst b (specMap A B) ⁻¹ᵁ U.1) le_top) :=
  (isIso_pushoutSection_iff (IsPullback.of_hasPullback b (specMap A B)) (by simp) (by simp)
    (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) U.2)

theorem appTop_eq_appLE_top {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appTop = f.appLE ⊤ ⊤ le_top := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem hasRegularLocalFibers_appLE_pullback_fst (h : HasRegularLocalFibersOfPushout.{u}) (A B : Type u) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] (hreg : IsRegularAlgebra A B) {S' : Scheme.{u}}
    (b : S' ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType b] (U : S'.affineOpens) :
    HasRegularLocalFibers ((pullback.fst b (specMap A B)).appLE U.1 (pullback.fst b (specMap A B) ⁻¹ᵁ U.1)
      le_rfl).hom := by
  let α : A →+* Γ(S', U.1) := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ b.appLE ⊤ U.1 le_top).hom
  let : Algebra A Γ(S', U.1) := α.toAlgebra
  have : Algebra.FiniteType A Γ(S', U.1) := by
    have h1 : (b.appLE ⊤ U.1 le_top).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) b inferInstance ⟨⊤, isAffineOpen_top _⟩ U
        le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact h1.comp h2
  refine h A B Γ(S', U.1) Γ(pullback b (specMap A B), pullback.fst b (specMap A B) ⁻¹ᵁ U.1) _
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
      (pullback.snd b (specMap A B)).appLE ⊤ (pullback.fst b (specMap A B) ⁻¹ᵁ U.1) le_top).hom ?_ hreg
  refine (isPushout_sections_pullback_specMap A B b U).of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [α, RingHom.algebraMap_toAlgebra]
  · rw [← appTop_eq_appLE_top, Scheme.ΓSpecIso_naturality]
  · simp
  · simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem stalkMapHasRegularLocalFibersOfPullback_of_pushout (h : HasRegularLocalFibersOfPushout.{u}) : StalkMapHasRegularLocalFibersOfPullback.{u} := by
  intro A B _ _ _ _ _ hreg S' b _ x Q _
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((pullback.fst b (specMap A B)).base x)) isOpen_univ
  have hx : x ∈ pullback.fst b (specMap A B) ⁻¹ᵁ U := hxU
  exact hasRegularLocalFibers_of_arrowIso (IsAffineOpen.arrowStalkMapIso (pullback.fst b (specMap A B)) U hU
    (pullback.fst b (specMap A B) ⁻¹ᵁ U) (hU.preimage _) le_rfl hx)
    (hasRegularLocalFibers_localRingHom _ _ _
      (congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU _ (hU.preimage _) le_rfl hx)).symm
      (hasRegularLocalFibers_appLE_pullback_fst h A B hreg b ⟨U, hU⟩)) Q

theorem localResolutionPropertyOfCompletion_of_completion_of_pushout (hCF : CompletionIsNoetherianComplete.{u}) (h : HasRegularLocalFibersOfPushout.{u}) : LocalResolutionPropertyOfCompletion.{u} :=
  localResolutionPropertyOfCompletion_of_stalkMap hCF (stalkMapHasRegularLocalFibersOfPullback_of_pushout h)

theorem localResolutionPropertyOfCompletion_of_pushout (h : HasRegularLocalFibersOfPushout.{u}) : LocalResolutionPropertyOfCompletion.{u} :=
  localResolutionPropertyOfCompletion_of_completion_of_pushout completionIsNoetherianComplete h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
