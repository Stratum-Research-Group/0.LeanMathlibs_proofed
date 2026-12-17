import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.OpenBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.isPullback_subscheme_base_change {X Y V : Scheme.{u}} (φ : Y ⟶ X) (g : V ⟶ X) (I : Y.IdealSheafData) :
    IsPullback (pullback.fst (pullback.fst φ g) I.subschemeι ≫ pullback.snd φ g)
      (pullback.snd (pullback.fst φ g) I.subschemeι) g (I.subschemeι ≫ φ) :=
  ((IsPullback.of_hasPullback (pullback.fst φ g) I.subschemeι).flip.paste_vert
    (IsPullback.of_hasPullback φ g)).flip

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.map_comap_comm_open_base_change : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSheafMapCommutesWithOpenBaseChange.{u} := by
  intro X Y V φ _ g _ I
  ext W : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have e : (I.comap (pullback.fst φ g)).subschemeι ≫ pullback.snd φ g =
      (I.comapIso (pullback.fst φ g)).hom ≫
        (pullback.fst (pullback.fst φ g) I.subschemeι ≫ pullback.snd φ g) := by
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
  symm
  show ((I.comap (pullback.fst φ g)).subschemeι ≫ pullback.snd φ g).ker.ideal W = _
  rw [e, Scheme.Hom.ker_comp_of_isIso,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.isPullback_subscheme_base_change φ g I) W]
  rfl

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_of_isIso {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f] : Function.Bijective f :=
  ConcreteCategory.bijective_of_isIso f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.isIso_map_homOfLE_of_le_of_le {Z : Scheme.{u}} {A B : Z.Opens} (h : A ≤ B) (h' : B ≤ A) :
    IsIso (Z.presheaf.map (homOfLE h).op) := by
  have : homOfLE h = eqToHom (le_antisymm h h') := Subsingleton.elim _ _
  rw [this, eqToHom_op]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_comp {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Bijective f)
    (hg : Function.Bijective g) : Function.Bijective (f ≫ g) := by
  have : ⇑(ConcreteCategory.hom (f ≫ g)) = g ∘ f := by ext; simp
  rw [this]
  exact hg.comp hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_right_of_bijective_comp {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (hfg : Function.Bijective (f ≫ g))
    (hf : Function.Bijective f) : Function.Bijective g := by
  have : ⇑(ConcreteCategory.hom (f ≫ g)) = g ∘ f := by ext; simp
  rw [this] at hfg
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨a', rfl⟩ := hf.2 a
    obtain ⟨b', rfl⟩ := hf.2 b
    exact congrArg _ (hfg.1 hab)
  · obtain ⟨a, ha⟩ := hfg.2 c
    exact ⟨_, ha⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.appLE_eq_of_eq {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (U : B.Opens) (V : A.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.bijective_app_top_pullback_snd {X Y : Scheme.{u}} (φ : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (h : Function.Bijective (φ.app U)) : Function.Bijective (pullback.snd φ hU.fromSpec).appTop := by
  set p := pullback.fst φ hU.fromSpec
  set s := pullback.snd φ hU.fromSpec
  have hsp : s ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) = ⊤ := by rw [hU.fromSpec_preimage_self]; rfl
  have hpp : p ⁻¹ᵁ (φ ⁻¹ᵁ U) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage, hsp]
  have e1 : (⊤ : (pullback φ hU.fromSpec).Opens) ≤ p ⁻¹ᵁ (φ ⁻¹ᵁ U) := hpp.ge
  have e2 : (⊤ : (pullback φ hU.fromSpec).Opens) ≤ s ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) := hsp.ge
  have e1' : (⊤ : (pullback φ hU.fromSpec).Opens) ≤ (p ≫ φ) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]; exact e1
  have e2' : (⊤ : (pullback φ hU.fromSpec).Opens) ≤ (s ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]; exact e2
  have hA : (p ≫ φ).appLE U ⊤ e1' = (s ≫ hU.fromSpec).appLE U ⊤ e2' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.appLE_eq_of_eq pullback.condition _ _ _ _
  rw [Scheme.Hom.comp_appLE, Scheme.Hom.comp_appLE] at hA
  have hp : IsIso (p.appLE (φ ⁻¹ᵁ U) ⊤ e1') := by
    have : IsIso (p.app (φ ⁻¹ᵁ U)) := by
      refine Scheme.Hom.isIso_app p _ ?_
      rw [Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec]
    have : IsIso ((pullback φ hU.fromSpec).presheaf.map (homOfLE e1).op) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.isIso_map_homOfLE_of_le_of_le _ le_top
    show IsIso (p.app (φ ⁻¹ᵁ U) ≫ (pullback φ hU.fromSpec).presheaf.map (homOfLE e1).op)
    infer_instance
  have hL : Function.Bijective (φ.app U ≫ p.appLE (φ ⁻¹ᵁ U) ⊤ e1') :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_comp _ _ h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_of_isIso _)
  rw [hA] at hL
  have hfs : IsIso (hU.fromSpec.app U) := by
    rw [IsAffineOpen.fromSpec_app_self]; infer_instance
  have hS : Function.Bijective (s.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ e2') :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_right_of_bijective_comp _ _ hL (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_of_isIso _)
  have hE := Scheme.Hom.map_appLE' s (le_top : (⊤ : (pullback φ hU.fromSpec).Opens) ≤ s ⁻¹ᵁ ⊤)
    hU.fromSpec_preimage_self
  have hT : s.appTop = s.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE s
  rw [hT, ← hE]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_comp _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.bijective_of_isIso _) hS

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.OpenBaseChange.OpenBaseChange
