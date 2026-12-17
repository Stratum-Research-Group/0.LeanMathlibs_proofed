import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.AffineTorusPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorsors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isPullback_toSpecInt_of_cover {X W : Scheme.{u}} (pr : W ⟶ X) (g : W ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u}) {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, IsPullback (pr ∣_ U i) ((pr ⁻¹ᵁ U i).ι ≫ g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt)) :
    IsPullback pr g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) := by
  let ℓ : W ⟶ pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) := pullback.lift pr g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext _ _)
  have hℓf : ℓ ≫ pullback.fst _ _ = pr := pullback.lift_fst _ _ _
  have hℓs : ℓ ≫ pullback.snd _ _ = g := pullback.lift_snd _ _ _
  have hℓ : IsIso ℓ := by
    have hcov : iSup (fun i => (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt)) ⁻¹ᵁ U i) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hcov).mpr ?_
    intro i
    have hF := (isPullback_morphismRestrict (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt)) (U i)).paste_vert
      (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext ((U i).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _)] at hF
    let e := (h i).isoIsPullback _ _ hF
    have he : e.hom ≫ (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) ⁻¹ᵁ U i).ι = (pr ⁻¹ᵁ U i).ι ≫ ℓ := by
      apply pullback.hom_ext
      · have h1 : e.hom ≫ (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) ∣_ U i) = pr ∣_ U i :=
          (h i).isoIsPullback_hom_fst _ _ hF
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, h1, morphismRestrict_ι, Category.assoc, hℓf]
      · have h2 : e.hom ≫ ((pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) ⁻¹ᵁ U i).ι ≫ pullback.snd _ _) =
            (pr ⁻¹ᵁ U i).ι ≫ g :=
          (h i).isoIsPullback_hom_snd _ _ hF
        rw [Category.assoc, h2, Category.assoc, hℓs]
    have hO : ℓ ⁻¹ᵁ (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) ⁻¹ᵁ U i) = pr ⁻¹ᵁ U i := by
      rw [← hℓf]; rfl
    have : ℓ ∣_ (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) ⁻¹ᵁ U i) = (W.isoOfEq hO).hom ≫ e.hom := by
      rw [← cancel_mono (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) ⁻¹ᵁ U i).ι, morphismRestrict_ι, Category.assoc, he,
        ← Category.assoc, Scheme.isoOfEq_hom_ι]
    change IsIso _
    rw [this]
    infer_instance
  exact (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt)).of_iso (asIso ℓ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [hℓf]) (by simp [hℓs]) (by simp) (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentInt_ringHom_C_eq {R : Type u} [CommRing R] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u} →+* R) (a : ULift.{u} ℤ) : f (C a) = g (C a) :=
  RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom_ext (f.comp C) (g.comp C)) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isPullback_toSpecInt_of_affine {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (U : X.affineOpens)
    (hA : IsAffineOpen (pr ⁻¹ᵁ U.1)) (hB : Function.Bijective (eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1)))) :
    IsPullback (pr ∣_ U.1) ((pr ⁻¹ᵁ U.1).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) := by
  have hP := isPullback_SpecMap_of_isPushout _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_isPushout Γ(X, U.1))
  let E : Γ(X, U.1)[T;T⁻¹] ≃+* Γ(W, pr ⁻¹ᵁ U.1) := RingEquiv.ofBijective _ hB
  let eR : CommRingCat.of (Γ(X, U.1)[T;T⁻¹]) ≅ Γ(W, pr ⁻¹ᵁ U.1) := E.toCommRingCatIso
  have hEC : CommRingCat.ofHom C ≫ eR.hom = pr.app U.1 := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a => ?_
    simp [eR, E, eval₂_C]
  have hET : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT _)) ≫ eR.hom =
      CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ) ≫ W.presheaf.map (homOfLE (le_top : pr ⁻¹ᵁ U.1 ≤ ⊤)).op := by
    apply CommRingCat.hom_ext
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext
    · intro a
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentInt_ringHom_C_eq _ _ a
    · simp [eR, E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT, eval₂_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit]
  let e₁ : Spec (CommRingCat.of (Γ(X, U.1)[T;T⁻¹])) ≅ ↑(pr ⁻¹ᵁ U.1) :=
    (Scheme.Spec.mapIso eR.op).symm ≪≫ hA.isoSpec.symm
  have hnat : hA.isoSpec.inv ≫ pr ∣_ U.1 = Spec.map (pr.app U.1) ≫ U.2.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (Scheme.Opens.toSpecΓ_naturality pr U.1).symm
  refine hP.of_iso e₁ U.2.isoSpec.symm (Iso.refl _) (Iso.refl _) ?_ ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext _ _)
  · have he : e₁.hom = Spec.map eR.inv ≫ hA.isoSpec.inv := rfl
    rw [he, Iso.symm_hom, Category.assoc, hnat, ← Category.assoc, ← Spec.map_comp, ← hEC, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · have he : e₁.hom = Spec.map eR.inv ≫ hA.isoSpec.inv := rfl
    rw [he, Iso.refl_hom, Category.comp_id, Category.assoc, ← Category.assoc hA.isoSpec.inv,
      IsAffineOpen.isoSpec_inv_ι, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus, ← Category.assoc hA.fromSpec, IsAffineOpen.fromSpec_toSpecΓ,
      ← Spec.map_comp, ← Spec.map_comp, ← hET, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_of_action {X W : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (hc : c.IsAdmissible)
    (hact : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback pr τ := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isPullback_toSpecInt_of_cover pr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ) (fun i : c.charts => i.1.1) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨U, hU, hx⟩ := hc.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hx⟩
  · intro i
    obtain ⟨-, hA, hB, -⟩ := hact i.1 i.2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isPullback_toSpecInt_of_affine pr τ i.1 hA hB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.trivialTorusTorsor_of_action : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorOfAction.{u} := by
  intro X W c pr act τ hc hact U
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isAffineOpen_and_bijective_of_isTorusPullback pr τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_of_action c pr act τ hc hact) U

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_of_isTrivialTorusTorsor {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback pr τ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isPullback_toSpecInt_of_cover pr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ) (fun U : X.affineOpens => U.1) (iSup_affineOpens_eq_top X)
    (fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isPullback_toSpecInt_of_affine pr τ U (h U).1 (h U).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.trivialTorusTorsor_pullback : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorPullback.{u} := by
  intro X X' W W' pr τ ν pr' νW hG hp U'
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isAffineOpen_and_bijective_of_isTorusPullback pr' _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_pullback pr τ ν pr' νW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_of_isTrivialTorusTorsor pr τ hG) hp) U'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorsors
