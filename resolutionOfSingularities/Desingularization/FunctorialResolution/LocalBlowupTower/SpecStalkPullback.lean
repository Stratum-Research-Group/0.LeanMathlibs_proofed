import Desingularization.FunctorialResolution.LocalBlowupTower.EffectiveCartierSupport
import Desingularization.FunctorialResolution.LocalBlowupTower.FirstStage
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

theorem isIso_stalkMap_of_isPullback_specStalk {X T T' : Scheme.{u}} (x : X) (q : T ⟶ X) (g : T' ⟶ T)
    (h : T' ⟶ Spec (X.presheaf.stalk x)) (H : IsPullback g h q (X.fromSpecStalk x)) (t : T') :
    IsIso (g.stalkMap t) := by
  have : IsPreimmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) H.flip
    (Desingularization.FunctorialResolution.RegularityAlongSmooth.flat_fromSpecStalk X x)
  exact Desingularization.FunctorialResolution.RegularityAlongSmooth.isIso_stalkMap_of_flat_preimmersion g t

theorem specializes_of_isPullback_specStalk {X T T' : Scheme.{u}} (x : X) (q : T ⟶ X) (g : T' ⟶ T)
    (h : T' ⟶ Spec (X.presheaf.stalk x)) (H : IsPullback g h q (X.fromSpecStalk x)) (t : T') :
    q (g t) ⤳ x := by
  have hq : q (g t) = X.fromSpecStalk x (h t) := by
    rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
  have hmem : X.fromSpecStalk x (h t) ∈ Set.range (X.fromSpecStalk x) := ⟨h t, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hmem
  rw [hq]
  exact hmem

theorem mem_nonZeroDivisors_of_isIso {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f] {t : A} (ht : t ∈ nonZeroDivisors A) :
    f t ∈ nonZeroDivisors B := by
  let e : A ≃+* B := (asIso f).commRingCatIsoToRingEquiv
  have he : ∀ a, e a = f a := fun _ => rfl
  rw [← he]
  rw [mem_nonZeroDivisors_iff] at ht ⊢
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have := ht.1 (e.symm y) (by
      apply e.injective
      rw [map_mul, RingEquiv.apply_symm_apply, map_zero]
      exact hy)
    simpa using congrArg e this
  · have := ht.2 (e.symm y) (by
      apply e.injective
      rw [map_mul, RingEquiv.apply_symm_apply, map_zero]
      exact hy)
    simpa using congrArg e this

theorem app_top_germ_comp {Z Z' X : Scheme.{u}} (g : Z' ⟶ Z) (F : Z ⟶ X) (z : Z') :
    (g ≫ F).appTop ≫ Z'.presheaf.germ ⊤ z trivial =
      F.appTop ≫ Z.presheaf.germ ⊤ (g z) trivial ≫ g.stalkMap z := by
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  congr 1
  exact (Scheme.Hom.germ_stalkMap g ⊤ z trivial).symm

theorem stalkwise_principal_of_isIso_stalkMap {Z Z' X : Scheme.{u}} (g : Z' ⟶ Z) (F : Z ⟶ X) (I : Ideal Γ(X, ⊤)) (z : Z')
    [IsIso (g.stalkMap z)]
    (h : ∃ t ∈ nonZeroDivisors (Z.presheaf.stalk (g z)),
      I.map ((F.appTop ≫ Z.presheaf.germ ⊤ (g z) trivial).hom) = Ideal.span {t}) :
    ∃ t ∈ nonZeroDivisors (Z'.presheaf.stalk z),
      I.map (((g ≫ F).appTop ≫ Z'.presheaf.germ ⊤ z trivial).hom) = Ideal.span {t} := by
  obtain ⟨t, ht, hI⟩ := h
  refine ⟨g.stalkMap z t, mem_nonZeroDivisors_of_isIso (g.stalkMap z) ht, ?_⟩
  rw [app_top_germ_comp, ← Category.assoc, CommRingCat.hom_comp, ← Ideal.map_map, hI,
    Ideal.map_span, Set.image_singleton]

theorem isEffectiveCartier_comap_of_stalkwise_principal (hEC : IsEffectiveCartierOfStalkwisePrincipal.{u}) {X Z : Scheme.{u}} [IsAffine X] [IsLocallyNoetherian Z]
    (f : Z ⟶ X) (I : Ideal Γ(X, ⊤))
    (h : ∀ z : Z, ∃ t ∈ nonZeroDivisors (Z.presheaf.stalk z),
      I.map ((f.appTop ≫ Z.presheaf.germ ⊤ z trivial).hom) = Ideal.span {t}) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop I).comap f) := by
  apply hEC Z
  intro z
  obtain ⟨V, hV, hzV, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens)
      (TopologicalSpace.Opens.mem_top z)
  obtain ⟨t, ht, hI⟩ := h z
  refine ⟨⟨V, hV⟩, hzV, t, ht, ?_⟩
  have hle : (⟨V, hV⟩ : Z.affineOpens).1 ≤ f ⁻¹ᵁ (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens).1 :=
    le_top
  rw [Desingularization.FunctorialResolution.CartierPullback.comap_ideal_eq_map f
    (Scheme.IdealSheafData.ofIdealTop I) ⟨⊤, isAffineOpen_top X⟩ ⟨V, hV⟩ hle, ← Ideal.map_map,
    Desingularization.FunctorialResolution.CartierPullback.map_restrict_map_germ, ← hI]
  have h0 : (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩ = I := by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [Subsingleton.elim (homOfLE _) (𝟙 (⊤ : X.Opens)), op_id, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, Ideal.map_id]
  rw [h0, CommRingCat.hom_comp, ← Ideal.map_map]
  rfl

end Desingularization.FunctorialResolution.LocalBlowupTower
