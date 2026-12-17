import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.FiniteLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option maxHeartbeats 400000 in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_finite_of_integrallyClosed {B N : Scheme.{u}} (ν' : N ⟶ B) [IsFinite ν'] (C K : Type u) [CommRing C] [IsDomain C]
    [Field K] [Algebra C K] [IsFractionRing C K] [IsIntegrallyClosed C] (h : Spec (CommRingCat.of C) ⟶ B)
    (σ₀ : Spec (CommRingCat.of K) ⟶ N)
    (hσ : σ₀ ≫ ν' = Spec.map (CommRingCat.ofHom (algebraMap C K)) ≫ h) :
    ∃ s : Spec (CommRingCat.of C) ⟶ N, s ≫ ν' = h := by
  have : IsAffine (pullback h ν') := isAffine_of_isAffineHom (pullback.fst h ν')
  let ι := Spec.map (CommRingCat.ofHom (algebraMap C K))
  let σP : Spec (CommRingCat.of K) ⟶ pullback h ν' := pullback.lift ι σ₀ hσ.symm
  let fA := (pullback.fst h ν').appTop
  let e := (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom
  let ρ : Γ(pullback h ν', ⊤) →+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.comp σP.appTop.hom
  have hcomp : ρ.comp fA.hom = (algebraMap C K).comp e := by
    have h1 : fA ≫ σP.appTop = ι.appTop := by
      rw [← Scheme.Hom.comp_appTop, pullback.lift_fst]
    have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap C K))
    rw [← h1, Category.assoc] at h2
    exact congrArg CommRingCat.Hom.hom h2
  have hmem : ∀ d, ρ d ∈ (algebraMap C K).range := by
    intro d
    obtain ⟨q, hq, hq0⟩ := (pullback.fst h ν').isIntegral_app ⊤ (isAffineOpen_top _) d
    have hint : IsIntegral C (ρ d) := by
      refine ⟨q.map e, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂]
      erw [hq0]; exact map_zero _
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact ⟨c, hc⟩
  let E := RingEquiv.ofBijective (algebraMap C K).rangeRestrict
    ⟨fun a b hab => IsFractionRing.injective C K (congrArg Subtype.val hab),
      RingHom.rangeRestrict_surjective _⟩
  let ψ : Γ(pullback h ν', ⊤) →+* C := E.symm.toRingHom.comp (ρ.codRestrict _ hmem)
  have hψ : ∀ d, algebraMap C K (ψ d) = ρ d := by
    intro d
    have := congrArg Subtype.val (E.apply_symm_apply (ρ.codRestrict _ hmem d))
    exact this
  let s' : Spec (CommRingCat.of C) ⟶ pullback h ν' :=
    Spec.map (CommRingCat.ofHom ψ) ≫ (pullback h ν').isoSpec.inv
  have hs' : s' ≫ pullback.fst h ν' = 𝟙 _ := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop,
      ← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of C)).hom, Category.assoc, Category.assoc,
      Scheme.ΓSpecIso_naturality, Category.id_comp]
    ext x
    apply IsFractionRing.injective C K
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    rw [hψ]
    have key : ∀ y, (Scheme.ΓSpecIso Γ(pullback h ν', ⊤)).hom.hom
        (((pullback h ν').isoSpec.inv.appTop).hom y) = y := by
      intro y
      have h3 := congrArg Scheme.Hom.appTop (pullback h ν').isoSpec.hom_inv_id
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h3
      have e2 : (pullback h ν').isoSpec.hom.appTop = (Scheme.ΓSpecIso _).hom := Scheme.toSpecΓ_appTop _
      rw [e2] at h3
      exact congrArg (fun f => CommRingCat.Hom.hom f y) h3
    erw [key]
    exact RingHom.congr_fun hcomp x
  refine ⟨s' ≫ pullback.snd h ν', ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs', Category.id_comp]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.FiniteLifts
