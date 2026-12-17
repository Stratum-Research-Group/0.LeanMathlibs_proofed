import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.FlatKernelComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isSchemeTheoreticallyDominant_toImage {Z Y : Scheme.{u}} (f : Z ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (X := f.image)
    (fun U : Y.affineOpens => ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    rfl
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_comp_of_dominant {Z W Y Y' : Scheme.{u}} (a : Z ⟶ W) (ι : W ⟶ Y) (g : Y' ⟶ Y)
    [Flat g] [IsSchemeTheoreticallyDominant a] [QuasiCompact a] :
    Scheme.Hom.ker (pullback.snd (a ≫ ι) g) = Scheme.Hom.ker (pullback.snd ι g) := by
  have e : pullback.snd (a ≫ ι) g = (pullbackRightPullbackFstIso ι g a).inv ≫
      pullback.snd a (pullback.fst ι g) ≫ pullback.snd ι g := by simp
  rw [e, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp,
    (pullback.snd a (pullback.fst ι g)).ker_eq_bot, Scheme.IdealSheafData.map_bot]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comap_of_flat {Z Y Y' : Scheme.{u}} (f : Z ⟶ Y) [QuasiCompact f] (g : Y' ⟶ Y) [Flat g] :
    (Scheme.Hom.ker f).comap g = Scheme.Hom.ker (pullback.snd f g) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isSchemeTheoreticallyDominant_toImage f
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_comp_of_dominant f.toImage f.imageι g
  rw [Scheme.Hom.toImage_imageι] at h1
  rw [h1, ← pullbackSymmetry_hom_comp_fst, Scheme.Hom.ker_comp_of_isIso]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_congr {W Y Y' : Scheme.{u}} {u v : W ⟶ Y} (g : Y' ⟶ Y) (e : u = v) :
    Scheme.Hom.ker (pullback.snd u g) = Scheme.Hom.ker (pullback.snd v g) := by
  subst e
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.comap_inf_of_flat {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] (I I' : Y.IdealSheafData) :
    (I ⊓ I').comap g = I.comap g ⊓ I'.comap g := by
  let h : I.subscheme ⨿ I'.subscheme ⟶ Y := coprod.desc I.subschemeι I'.subschemeι
  have e1 : Scheme.Hom.ker ((coprodOpenCover.{u, 0} I.subscheme I'.subscheme).f (Sum.inl PUnit.unit) ≫ h) = I := by
    show Scheme.Hom.ker (coprod.inl ≫ h) = I
    rw [coprod.inl_desc, Scheme.IdealSheafData.ker_subschemeι]
  have e2 : Scheme.Hom.ker ((coprodOpenCover.{u, 0} I.subscheme I'.subscheme).f (Sum.inr PUnit.unit) ≫ h) = I' := by
    show Scheme.Hom.ker (coprod.inr ≫ h) = I'
    rw [coprod.inr_desc, Scheme.IdealSheafData.ker_subschemeι]
  have hk : I ⊓ I' = h.ker := by
    rw [← h.iInf_ker_openCover_map_comp (coprodOpenCover.{u, 0} I.subscheme I'.subscheme)]
    refine le_antisymm (le_iInf ?_) (le_inf ?_ ?_)
    · rintro (⟨⟩ | ⟨⟩)
      · exact inf_le_left.trans e1.ge
      · exact inf_le_right.trans e2.ge
    · exact (iInf_le _ (Sum.inl PUnit.unit)).trans e1.le
    · exact (iInf_le _ (Sum.inr PUnit.unit)).trans e2.le
  have hI : ∀ J : Y.IdealSheafData, J.comap g = Scheme.Hom.ker (pullback.snd J.subschemeι g) := by
    intro J
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comap_of_flat, Scheme.IdealSheafData.ker_subschemeι]
  have piece : ∀ {W : Scheme.{u}} (c : W ⟶ I.subscheme ⨿ I'.subscheme),
      Scheme.Hom.ker (pullback.fst (pullback.fst h g) c ≫ pullback.snd h g) =
        Scheme.Hom.ker (pullback.snd (c ≫ h) g) := by
    intro W c
    rw [← pullbackSymmetry_hom_comp_snd_assoc, ← pullbackRightPullbackFstIso_hom_snd,
      Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp_of_isIso]
  have f1 : Scheme.Hom.ker (((coprodOpenCover.{u, 0} I.subscheme I'.subscheme).pullback₁ (pullback.fst h g)).f
      (Sum.inl PUnit.unit) ≫ pullback.snd h g) = Scheme.Hom.ker (pullback.snd I.subschemeι g) := by
    show Scheme.Hom.ker (pullback.fst (pullback.fst h g) coprod.inl ≫ pullback.snd h g) = _
    rw [piece, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_congr g (coprod.inl_desc _ _)]
  have f2 : Scheme.Hom.ker (((coprodOpenCover.{u, 0} I.subscheme I'.subscheme).pullback₁ (pullback.fst h g)).f
      (Sum.inr PUnit.unit) ≫ pullback.snd h g) = Scheme.Hom.ker (pullback.snd I'.subschemeι g) := by
    show Scheme.Hom.ker (pullback.fst (pullback.fst h g) coprod.inr ≫ pullback.snd h g) = _
    rw [piece, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_congr g (coprod.inr_desc _ _)]
  rw [hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comap_of_flat, hI I, hI I',
    ← (pullback.snd h g).iInf_ker_openCover_map_comp
      ((coprodOpenCover.{u, 0} I.subscheme I'.subscheme).pullback₁ (pullback.fst h g))]
  refine le_antisymm (le_inf ?_ ?_) (le_iInf ?_)
  · exact (iInf_le _ (Sum.inl PUnit.unit)).trans f1.le
  · exact (iInf_le _ (Sum.inr PUnit.unit)).trans f2.le
  · rintro (⟨⟩ | ⟨⟩)
    · exact inf_le_left.trans f1.ge
    · exact inf_le_right.trans f2.ge

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.quasiCompact_subschemeι_comp_pullbackFst {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    QuasiCompact (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) := by
  have : QuasiCompact (X.fromSpecStalk ξ) := quasiCompact_of_noetherianSpace_source _
  infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.comap_finset_inf {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] {ι : Type*} (s : Finset ι)
    (I : ι → Y.IdealSheafData) : (s.inf I).comap g = s.inf (fun i => (I i).comap g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.comap_top]
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.comap_inf_of_flat, ih]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.comap_iInf_of_finite {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] {ι : Type*} [Finite ι]
    (I : ι → Y.IdealSheafData) : (⨅ i, I i).comap g = ⨅ i, (I i).comap g := by
  cases nonempty_fintype ι
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.comap_finset_inf]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.FlatKernelComparison
