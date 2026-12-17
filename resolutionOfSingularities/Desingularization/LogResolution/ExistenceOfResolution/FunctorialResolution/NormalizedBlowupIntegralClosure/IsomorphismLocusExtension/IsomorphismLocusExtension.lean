import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.IsomorphismLocusExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.hom_ext_of_dense_of_isIso_restrict {Y' Y X X' : Scheme.{u}} (p : Y ⟶ X) [IsSeparated p] (R : X.Opens) [IsIso (p ∣_ R)]
    (q : Y' ⟶ X') (f : X' ⟶ X) [IsReduced Y'] (U : Y'.Opens) (hU : Dense (U : Set Y'))
    (hUR : ∀ y ∈ U, f (q y) ∈ R) {h1 h2 : Y' ⟶ Y} (e1 : h1 ≫ p = q ≫ f) (e2 : h2 ≫ p = q ≫ f) :
    h1 = h2 := by
  have hdom : IsDominant U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hU⟩
  refine ext_of_isDominant_of_isSeparated p (e1.trans e2.symm) U.ι ?_
  have hr : ∀ h : Y' ⟶ Y, h ≫ p = q ≫ f → Set.range (U.ι ≫ h) ⊆ Set.range (p ⁻¹ᵁ R).ι := by
    rintro h he _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show p ((U.ι ≫ h) y) ∈ R
    have : p ((U.ι ≫ h) y) = f (q (U.ι y)) := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, he]; rfl
    rw [this]
    exact hUR _ y.2
  have hk : IsOpenImmersion.lift (p ⁻¹ᵁ R).ι (U.ι ≫ h1) (hr h1 e1) =
      IsOpenImmersion.lift (p ⁻¹ᵁ R).ι (U.ι ≫ h2) (hr h2 e2) := by
    rw [← cancel_mono (p ∣_ R), ← cancel_mono R.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, e1, e2]
  rw [← IsOpenImmersion.lift_fac (p ⁻¹ᵁ R).ι (U.ι ≫ h1) (hr h1 e1),
    ← IsOpenImmersion.lift_fac (p ⁻¹ᵁ R).ι (U.ι ≫ h2) (hr h2 e2), hk]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.isRegularLocalRing_stalk_of_isIso_restrict {Y X : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens) (hiso : IsIso (p ∣_ U)) (y : Y)
    (hy : p y ∈ U) (hreg : IsRegularLocalRing (X.presheaf.stalk (p y))) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  let b' : (p ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have i1 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 ((p ∣_ U) b')
  have i2 := ((isIso_iff_isIso_stalkMap (p ∣_ U)).mp hiso).2 b'
  have i3 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (p ⁻¹ᵁ U).ι)).2 b'
  have h1 : IsIso ((p ∣_ U ≫ U.ι).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' i1 i2
  have h2 : IsIso (((p ⁻¹ᵁ U).ι ≫ p).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (morphismRestrict_ι p U).symm b']; infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h2
  have h3 : IsIso (p.stalkMap ((p ⁻¹ᵁ U).ι b')) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i3 h2
  have hreg' : IsRegularLocalRing (X.presheaf.stalk (p ((p ⁻¹ᵁ U).ι b'))) := hreg
  have := hreg'
  have hr := IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap ((p ⁻¹ᵁ U).ι b'))).commRingCatIsoToRingEquiv
  exact hr

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.IsomorphismLocusExtension
