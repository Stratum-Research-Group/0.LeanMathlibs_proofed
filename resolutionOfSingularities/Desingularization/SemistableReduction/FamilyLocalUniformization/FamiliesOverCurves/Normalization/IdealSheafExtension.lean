import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory Limits
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber

theorem isLocalization_of_isPushout {R A O W : CommRingCat.{u}} (φ : R ⟶ A) (ψ : R ⟶ O) (g : A ⟶ W) (k : O ⟶ W)
    (H : IsPushout φ ψ g k) (M : Submonoid R) (hψ : @IsLocalization R _ M O _ ψ.hom.toAlgebra) :
    @IsLocalization A _ (M.map φ.hom) W _ g.hom.toAlgebra := by
  algebraize [φ.hom, ψ.hom, g.hom, k.hom, (φ ≫ g).hom]
  have : IsScalarTower R A W := .of_algebraMap_eq' rfl
  have : IsLocalization M O := hψ
  have : IsScalarTower R O W := .of_algebraMap_eq' (by
    show (φ ≫ g).hom = (ψ ≫ k).hom; rw [H.w])
  have H' : Algebra.IsPushout R A O W := CommRingCat.isPushout_iff_isPushout.mp H
  exact (Algebra.isLocalization_iff_isPushout (R := R) (S := M) (A := O) (T := A) (B := W)).mpr H'

theorem isLocalization_appLE_fromSpecStalk (B : Scheme.{u}) (t : B) (U : B.Opens) (hU : IsAffineOpen U) (ht : t ∈ U)
    (e : ⊤ ≤ B.fromSpecStalk t ⁻¹ᵁ U) :
    @IsLocalization Γ(B, U) _ (hU.primeIdealOf ⟨t, ht⟩).asIdeal.primeCompl
      Γ(Spec (B.presheaf.stalk t), ⊤) _ ((B.fromSpecStalk t).appLE U ⊤ e).hom.toAlgebra := by
  have h1 : (B.fromSpecStalk t).appLE U ⊤ e =
      B.presheaf.germ U t ht ≫ (Scheme.ΓSpecIso (B.presheaf.stalk t)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app ht, Category.assoc, Category.assoc,
      ← Functor.map_comp]
    have : ((homOfLE le_top).op ≫ (homOfLE e).op :
        (Opposite.op (⊤ : (Spec (B.presheaf.stalk t)).Opens)) ⟶ _) = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [this, CategoryTheory.Functor.map_id, Category.comp_id]
  let _ := TopCat.Presheaf.algebra_section_stalk B.presheaf (U := U) ⟨t, ht⟩
  have := hU.isLocalization_stalk ⟨t, ht⟩
  rw [h1]
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _
    (Scheme.ΓSpecIso (B.presheaf.stalk t)).symm.commRingCatIsoToRingEquiv).mp this

theorem isAffineHom_fromSpecStalk (B : Scheme.{u}) [B.IsSeparated] (t : B) :
    IsAffineHom (B.fromSpecStalk t) := by
  have : IsAffineHom (B.fromSpecStalk t ≫ terminal.from B) := inferInstance
  exact IsAffineHom.of_comp _ (terminal.from B)

theorem top_le_preimage_fromSpecStalk (B : Scheme.{u}) (t : B) (U : B.Opens) (ht : t ∈ U) :
    ⊤ ≤ B.fromSpecStalk t ⁻¹ᵁ U := by
  intro z _
  have hz : B.fromSpecStalk t z ∈ Set.range (B.fromSpecStalk t) := ⟨z, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hz
  exact hz.mem_open U.2 ht

set_option backward.isDefEq.respectTransparency.types false in
theorem comap_map_pullbackFst_fromSpecStalk (hCA : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u}) (B Y : Scheme.{u}) (h : Y ⟶ B) [B.IsSeparated] (t : B)
    (a : (pullback h (B.fromSpecStalk t)).IdealSheafData) :
    (a.map (pullback.fst h (B.fromSpecStalk t))).comap (pullback.fst h (B.fromSpecStalk t)) = a := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.isAffineHom_fromSpecStalk B t
  have hj : IsAffineHom (pullback.fst h (B.fromSpecStalk t)) :=
    MorphismProperty.pullback_fst _ _ this
  obtain ⟨_, ⟨U, hU, rfl⟩, htU, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
  have hfU := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.top_le_preimage_fromSpecStalk B t U htU
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := {V : Y.affineOpens // V.1 ≤ h ⁻¹ᵁ U})
    (fun V => ⟨pullback.fst h (B.fromSpecStalk t) ⁻¹ᵁ V.1.1, V.1.2.preimage _⟩) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : pullback.fst h (B.fromSpecStalk t) x ∈ h ⁻¹ᵁ U := by
      show h (pullback.fst h (B.fromSpecStalk t) x) ∈ U
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact hfU (show pullback.snd h (B.fromSpecStalk t) x ∈
        (⊤ : TopologicalSpace.Opens _) from trivial)
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx (h ⁻¹ᵁ U).2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWU⟩, hxW⟩
  · rintro ⟨V, hV⟩
    rw [hCA _ _ (pullback.fst h (B.fromSpecStalk t)) _ V ⟨_, V.2.preimage _⟩ le_rfl,
      Scheme.IdealSheafData.ideal_map_of_isAffineHom, Scheme.Hom.app_eq_appLE]
    have hUY : pullback.fst h (B.fromSpecStalk t) ⁻¹ᵁ V.1 =
        pullback.fst h (B.fromSpecStalk t) ⁻¹ᵁ V.1 ⊓ pullback.snd h (B.fromSpecStalk t) ⁻¹ᵁ ⊤ := by
      simp
    have H := (isIso_pushoutSection_iff (IsPullback.of_hasPullback h (B.fromSpecStalk t))
      hfU hV hUY).mp
      (isIso_pushoutSection_of_isAffineOpen _ hfU hV hUY hU (isAffineOpen_top _) V.2)
    have hL := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.isLocalization_of_isPushout _ _ _ _ H _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.isLocalization_appLE_fromSpecStalk B t U hU htU hfU)
    let _ := ((pullback.fst h (B.fromSpecStalk t)).appLE V.1
      (pullback.fst h (B.fromSpecStalk t) ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
    have := hL
    exact IsLocalization.map_under (R := Γ(Y, V.1))
      (M := (hU.primeIdealOf ⟨t, htU⟩).asIdeal.primeCompl.map (h.appLE U V.1 hV).hom)
      (S := Γ(pullback h (B.fromSpecStalk t), pullback.fst h (B.fromSpecStalk t) ⁻¹ᵁ V.1)) _

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber

set_option backward.isDefEq.respectTransparency.types false in
theorem existsComapEqOfSupportInClosedFiber : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.{u} := by
  intro hCA B Y h _ t htc a ha
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.isAffineHom_fromSpecStalk B t
  have hj : IsAffineHom (pullback.fst h (B.fromSpecStalk t)) :=
    MorphismProperty.pullback_fst _ _ this
  refine ⟨a.map (pullback.fst h (B.fromSpecStalk t)), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.comap_map_pullbackFst_fromSpecStalk hCA B Y h t a, ?_⟩
  intro y hy
  rw [Scheme.IdealSheafData.support_map] at hy
  have hcl : IsClosed (h ⁻¹' {t}) := htc.preimage h.continuous
  have hsub : pullback.fst h (B.fromSpecStalk t) '' a.support ⊆ h ⁻¹' {t} := by
    rintro _ ⟨x, hx, rfl⟩
    show h (pullback.fst h (B.fromSpecStalk t) x) = t
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ha x hx,
      Scheme.fromSpecStalk_closedPoint]
  exact closure_minimal hsub hcl hy

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
