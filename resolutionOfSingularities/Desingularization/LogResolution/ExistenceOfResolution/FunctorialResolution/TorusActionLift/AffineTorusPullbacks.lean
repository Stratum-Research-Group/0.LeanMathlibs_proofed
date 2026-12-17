import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.AffineTorusPullbacks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT (A : Type u) [CommRing A] : (A[T;T⁻¹])ˣ := (isUnit_T 1).unit

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitImage {R : Type u} [CommRing R] (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u} →+* R) : Rˣ :=
  ((isUnit_T (R := ULift.{u} ℤ) 1).map b).unit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_isPushout (A : Type u) [CommRing A] :
    IsPushout (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom A)) (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u}))
      (CommRingCat.ofHom (C : A →+* A[T;T⁻¹])) (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT A))) := by
  have w : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom A) ≫ CommRingCat.ofHom (C : A →+* A[T;T⁻¹]) =
      CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u}) ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT A)) :=
    CommRingCat.hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom_ext _ _)
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (eval₂ s.inl.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitImage s.inr.hom))) ?_ ?_ ?_
  · intro s
    ext a
    simp [eval₂_C]
  · intro s
    apply CommRingCat.hom_ext
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext
    · intro a
      exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom_ext (((CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT A)) ≫
        CommRingCat.ofHom (eval₂ s.inl.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitImage s.inr.hom))).hom).comp C) (s.inr.hom.comp C)) a
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitImage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT, eval₂_T]
  · intro s m h1 h2
    apply CommRingCat.hom_ext
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext
    · intro a
      have := congrArg (fun f => f.hom a) h1
      simpa [eval₂_C] using this
    · have := congrArg (fun f => f.hom (T 1)) h2
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitImage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT, eval₂_T] at this ⊢
      exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.appLE_eqToHom_eq {X W : Scheme.{u}} (f : W ⟶ X) (U V : X.Opens) (V' : W.Opens) (e : V' ≤ f ⁻¹ᵁ V)
    (h3 : Opposite.op U = Opposite.op V) (h4 : Opposite.op V' = Opposite.op (f ⁻¹ᵁ U)) :
    X.presheaf.map (eqToHom h3) ≫ f.appLE V V' e ≫ W.presheaf.map (eqToHom h4) =
      f.appLE U (f ⁻¹ᵁ U) le_rfl := by
  obtain rfl : U = V := Opposite.op_injective h3
  obtain rfl : V' = f ⁻¹ᵁ U := Opposite.op_injective h4
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.restrict_app_top_conj_eq_app {X W : Scheme.{u}} (f : W ⟶ X) (U : X.Opens) :
    U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
  rw [morphismRestrict_appTop]
  simp only [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv, Scheme.Hom.app_eq_appLE, Category.assoc,
    Scheme.Hom.appLE_map, eqToHom_op]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.appLE_eqToHom_eq _ _ _ _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ι_app_top_topIso_hom {W : Scheme.{u}} (O : W.Opens) :
    O.ι.appTop ≫ O.topIso.hom = W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (W.presheaf.map_comp _ _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isAffineOpen_and_bijective_of_isTorusPullback {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback pr τ) (U : X.affineOpens) :
    IsAffineOpen (pr ⁻¹ᵁ U.1) ∧ Function.Bijective (eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1))) := by
  have h1 := (isPullback_morphismRestrict pr U.1).paste_vert h
  have hP := isPullback_SpecMap_of_isPushout _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_isPushout Γ(X, U.1))
  have h2 : IsPullback ((pr ∣_ U.1) ≫ U.2.isoSpec.hom) ((pr ⁻¹ᵁ U.1).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ)
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom Γ(X, U.1)))) (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u}))) :=
    h1.of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext _ _)
  let φ := h2.isoIsPullback _ _ hP
  have hf : φ.hom ≫ Spec.map (CommRingCat.ofHom C) = (pr ∣_ U.1) ≫ U.2.isoSpec.hom :=
    h2.isoIsPullback_hom_fst _ _ hP
  have hs : φ.hom ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT _))) = (pr ⁻¹ᵁ U.1).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ :=
    h2.isoIsPullback_hom_snd _ _ hP
  refine ⟨IsAffine.of_isIso φ.hom, ?_⟩
  let ψ : CommRingCat.of (Γ(X, U.1)[T;T⁻¹]) ⟶ Γ(W, pr ⁻¹ᵁ U.1) :=
    (Scheme.ΓSpecIso _).inv ≫ φ.hom.appTop ≫ (pr ⁻¹ᵁ U.1).topIso.hom
  have : IsIso φ.hom.appTop := inferInstanceAs (IsIso (φ.hom.app ⊤))
  have : IsIso ψ := by simp only [ψ]; infer_instance
  have hψ : Function.Bijective ψ.hom := ConcreteCategory.bijective_of_isIso ψ
  have hC : CommRingCat.ofHom C ≫ ψ = pr.app U.1 := by
    simp only [ψ]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, hf,
      Scheme.Hom.comp_appTop_assoc]
    erw [IsAffineOpen.isoSpec_hom_appTop]
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.restrict_app_top_conj_eq_app pr U.1
  have hT : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT _)) ≫ ψ =
      CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ) ≫ W.presheaf.map (homOfLE (le_top : pr ⁻¹ᵁ U.1 ≤ ⊤)).op := by
    simp only [ψ]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, hs,
      Scheme.Hom.comp_appTop_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ι_app_top_topIso_hom]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc]
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  have heq : eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1)) = ψ.hom := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext
    · intro a
      have := congrArg (fun g => g.hom a) hC
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at this
      rw [eval₂_C, ← this]
    · have := congrArg (fun g => g.hom (T 1)) hT
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at this
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT, eval₂_T, zpow_one, IsUnit.unit_spec] at this
      rw [eval₂_T, zpow_one, this]
      rfl
  rw [heq]
  exact hψ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.AffineTorusPullbacks
