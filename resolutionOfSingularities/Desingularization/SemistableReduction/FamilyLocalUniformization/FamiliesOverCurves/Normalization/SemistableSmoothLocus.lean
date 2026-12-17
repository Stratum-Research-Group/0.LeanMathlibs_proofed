import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable

theorem bijective_hom_of_isIso {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso f] : Function.Bijective f.hom :=
  (asIso f).commRingCatIsoToRingEquiv.bijective

theorem isRegularLocalRing_stalk_opens_of_forall {B : Scheme.{u}}
    (hreg : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) ≤ 1) (V : B.Opens) :
    ∀ b : V.toScheme, IsRegularLocalRing (V.toScheme.presheaf.stalk b) ∧ ringKrullDim (V.toScheme.presheaf.stalk b) ≤ 1 := by
  intro b
  let eb : B.presheaf.stalk (V.ι b) ≃+* V.toScheme.presheaf.stalk b :=
    (asIso (V.ι.stalkMap b)).commRingCatIsoToRingEquiv
  have := (hreg (V.ι b)).1
  exact ⟨IsRegularLocalRing.of_ringEquiv eb, (ringKrullDim_eq_of_ringEquiv eb) ▸ (hreg (V.ι b)).2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable

theorem semistableOverSmoothLocusOfSmoothSemistable : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable.{u} := by
  intro hSm hT B Y W h π _ _ V hreg hsmV hiso w hw
  have : Nonempty V := ⟨⟨(π ≫ h) w, hw⟩⟩
  have hss : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (h ∣_ V) :=
    hSm (h ⁻¹ᵁ V).toScheme V.toScheme (h ∣_ V) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable.isRegularLocalRing_stalk_opens_of_forall hreg V)
  have hwU : w ∈ π ⁻¹ᵁ (h ⁻¹ᵁ V) := hw
  let w₁ : (π ⁻¹ᵁ (h ⁻¹ᵁ V)).toScheme := ⟨w, hwU⟩
  let φ : (h ⁻¹ᵁ V).toScheme ⟶ W := inv (π ∣_ (h ⁻¹ᵁ V)) ≫ (π ⁻¹ᵁ (h ⁻¹ᵁ V)).ι
  have hsq : φ ≫ (π ≫ h) = (h ∣_ V) ≫ V.ι := by
    rw [← cancel_epi (π ∣_ (h ⁻¹ᵁ V))]
    simp only [φ, Category.assoc, IsIso.hom_inv_id_assoc, morphismRestrict_ι, morphismRestrict_ι_assoc]
  have hpt : φ ((π ∣_ (h ⁻¹ᵁ V)) w₁) = w := by
    rw [← Scheme.Hom.comp_apply]
    simp only [φ, IsIso.hom_inv_id_assoc]
    rfl
  have := hT (h ⁻¹ᵁ V).toScheme W V.toScheme B φ V.ι (h ∣_ V) (π ≫ h) hsq ((π ∣_ (h ⁻¹ᵁ V)) w₁)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable.bijective_hom_of_isIso _) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable.bijective_hom_of_isIso _) (hss _)
  rwa [hpt] at this

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
