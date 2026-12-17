import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.LocallyNormalIntegralClosure
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup

namespace FromNormalization

set_option backward.isDefEq.respectTransparency false in
theorem isIso_fromNormalization_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {U : Y.Opens} (hU : IsAffineOpen U)
    (h : letI := (f.app U).hom.toAlgebra
      Function.Bijective (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)))) :
    IsIso (f.fromNormalization ∣_ U) := by
  let U' : Y.affineOpens := ⟨U, hU⟩
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ U'.1).ι (f.normalizationOpenCover.f U')
      (by simpa using congr($(f.fromNormalization_preimage U').1))
  have key : e.inv ≫ (f.fromNormalization ∣_ U'.1) ≫ U'.2.isoSpec.hom =
      Spec.map (f.normalizationDiagramMap.app (.op U'.1)) := by
    rw [← cancel_mono U'.2.fromSpec]
    simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]
  have hφ : IsIso (f.normalizationDiagramMap.app (.op U'.1)) := by
    let _ := (f.app U).hom.toAlgebra
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h
  have hS : IsIso (Spec.map (f.normalizationDiagramMap.app (.op U'.1))) :=
    ⟨⟨Spec.map (inv (f.normalizationDiagramMap.app (.op U'.1))), by
      rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id], by
      rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩⟩
  have h3 : f.fromNormalization ∣_ U'.1 =
      e.hom ≫ (e.inv ≫ (f.fromNormalization ∣_ U'.1) ≫ U'.2.isoSpec.hom) ≫ U'.2.isoSpec.inv := by
    simp
  rw [h3, key]
  infer_instance

theorem isIso_app_of_le {X W : Scheme.{u}} (ν : W ⟶ X) {U : X.Opens} [IsIso (ν ∣_ U)] {V : X.Opens}
    (h : V ≤ U) : IsIso (ν.app V) := by
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  have h1 : IsIso ((ν ∣_ U).app (U.ι ⁻¹ᵁ V)) := inferInstance
  rw [morphismRestrict_app] at h1
  have h2 : IsIso (ν.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) := by
    have hm : ν.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) = (ν.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) ≫
        W.presheaf.map (eqToHom (image_morphismRestrict_preimage ν U (U.ι ⁻¹ᵁ V))).op) ≫
        inv (W.presheaf.map (eqToHom (image_morphismRestrict_preimage ν U (U.ι ⁻¹ᵁ V))).op) := by
      simp
    rw [hm]
    exact IsIso.comp_isIso' h1 inferInstance
  rw [e] at h2
  exact h2

theorem exists_preimage_of_mem_of_isIso_restrict {X W : Scheme.{u}} (ν : W ⟶ X) {U : X.Opens} [IsIso (ν ∣_ U)] {x : X} (hx : x ∈ U) :
    ∃ w : W, ν w = x := by
  obtain ⟨y, hy⟩ : ∃ y : U.toScheme, U.ι y = x := ⟨⟨x, hx⟩, rfl⟩
  refine ⟨(ν ⁻¹ᵁ U).ι ((inv (ν ∣_ U)) y), ?_⟩
  rw [← hy, ← Scheme.Hom.comp_apply ((ν ⁻¹ᵁ U).ι) ν, ← morphismRestrict_ι, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (inv (ν ∣_ U)) (ν ∣_ U), IsIso.inv_hom_id]
  rfl

theorem isIntegrallyClosed_sections {X : Scheme.{u}} [IsIntegral X] (hX : IsNormalScheme X) {V : X.Opens}
    (hV : IsAffineOpen V) [Nonempty V] : IsIntegrallyClosed Γ(X, V) :=
  IsIntegrallyClosed.of_localization_maximal fun m _ _ =>
    (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.isIntegrallyClosed_localization_of_isLocallyNormal hX hV m).2

theorem bijective_algebraMap_integralClosure_of_isNormalScheme {X W : Scheme.{u}} (ν : W ⟶ X) [IsIntegral X] [IsIntegral W] (hX : IsNormalScheme X)
    {U : X.Opens} [IsIso (ν ∣_ U)] (hU : (U : Set X).Nonempty) {V : X.Opens} (hV : IsAffineOpen V)
    (hVn : (V : Set X).Nonempty) :
    letI := (ν.app V).hom.toAlgebra
    Function.Bijective (algebraMap Γ(X, V) (integralClosure Γ(X, V) Γ(W, ν ⁻¹ᵁ V))) := by
  letI := (ν.app V).hom.toAlgebra
  have gV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hVn)
  have gU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hVV : V ⊓ U ≤ V := inf_le_left
  have : Nonempty V := ⟨⟨_, gV⟩⟩
  have : Nonempty (V ⊓ U : X.Opens) := ⟨⟨_, ⟨gV, gU⟩⟩⟩
  have : IsIso (ν.app (V ⊓ U)) := isIso_app_of_le ν inf_le_right
  obtain ⟨w, hw⟩ := exists_preimage_of_mem_of_isIso_restrict ν gU
  have : Nonempty (ν ⁻¹ᵁ (V ⊓ U) : W.Opens) := ⟨⟨w, show ν w ∈ V ⊓ U from hw ▸ ⟨gV, gU⟩⟩⟩
  have := isIntegrallyClosed_sections hX hV
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have hWW : ν ⁻¹ᵁ (V ⊓ U) ≤ ν ⁻¹ᵁ V := fun _ h => h.1
  have nat : ∀ a, W.presheaf.map (homOfLE hWW).op (ν.app V a) =
      ν.app (V ⊓ U) (X.presheaf.map (homOfLE hVV).op a) := by
    intro a
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ν.naturality]
    rfl
  have rWinj : Function.Injective (W.presheaf.map (homOfLE hWW).op) := map_injective_of_isIntegral W _
  have rXinj : Function.Injective (X.presheaf.map (homOfLE hVV).op) := map_injective_of_isIntegral X _
  have appinj : Function.Injective (ν.app (V ⊓ U)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
  have hinj : Function.Injective (ν.app V) := by
    intro a b hab
    apply rXinj
    apply appinj
    rw [← nat, ← nat, hab]
  constructor
  · intro a b hab
    exact hinj (congrArg Subtype.val hab)
  · rintro ⟨s, hs⟩
    let ψ : Γ(W, ν ⁻¹ᵁ V) →+* X.functionField :=
      (X.germToFunctionField (V ⊓ U)).hom.comp
        ((inv (ν.app (V ⊓ U))).hom.comp (W.presheaf.map (homOfLE hWW).op).hom)
    have hψ : ∀ a, ψ (ν.app V a) = X.germToFunctionField V a := by
      intro a
      change X.germToFunctionField (V ⊓ U) ((inv (ν.app (V ⊓ U)))
        (W.presheaf.map (homOfLE hWW).op (ν.app V a))) = _
      rw [nat, ← CommRingCat.comp_apply (ν.app (V ⊓ U)) (inv (ν.app (V ⊓ U))), IsIso.hom_inv_id,
        CommRingCat.id_apply]
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have hcomp : (algebraMap Γ(X, V) X.functionField).comp (RingHom.id _) =
        ψ.comp (algebraMap Γ(X, V) Γ(W, ν ⁻¹ᵁ V)) := by
      ext a
      exact (hψ a).symm
    have hint : IsIntegral Γ(X, V) (ψ s) := IsIntegral.map_of_comp_eq (RingHom.id _) ψ hcomp hs
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (K := X.functionField)).mp hint
    refine ⟨a, Subtype.ext ?_⟩
    change ν.app V a = s
    apply rWinj
    rw [nat]
    have : X.presheaf.map (homOfLE hVV).op a =
        (inv (ν.app (V ⊓ U))) (W.presheaf.map (homOfLE hWW).op s) := by
      apply X.germToFunctionField_injective (V ⊓ U)
      rw [TopCat.Presheaf.germ_res_apply]
      exact ha
    rw [this, ← CommRingCat.comp_apply (inv (ν.app (V ⊓ U))) (ν.app (V ⊓ U)), IsIso.inv_hom_id,
      CommRingCat.id_apply]

end FromNormalization

theorem isIsoFromNormalizationOfNormal : IsIsoFromNormalizationOfNormal.{u} := by
  intro X W ν _ _ hX hXn hW ⟨U, hU, hiso⟩
  have := hX
  have := hW
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  refine ⟨V, hxV, ?_⟩
  rw [MorphismProperty.isomorphisms.iff]
  exact FromNormalization.isIso_fromNormalization_restrict ν hV (FromNormalization.bijective_algebraMap_integralClosure_of_isNormalScheme ν hXn hU hV ⟨x, hxV⟩)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup
