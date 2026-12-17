import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Integrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Specialization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IrreducibleAffineOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.NormalizationOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniquenessSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NormalBirationalSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.bijective_app_of_isIrreducible {X Y : Scheme.{u}} (φ : Y ⟶ X) [UniversallyClosed φ] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) [IsReduced Y]
    (U0 : X.Opens) (hU0 : Dense (U0 : Set X)) [IsIso (φ ∣_ U0)] (hD : Dense ((φ ⁻¹ᵁ U0 : Y.Opens) : Set Y))
    (U : X.Opens) (hU : IsAffineOpen U) (hirr : IsIrreducible (U : Set X)) :
    Function.Bijective (φ.app U) := by
  have : IsReduced X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal hN
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr.closure isClosed_closure
  have hgen : ∀ z ∈ U, η ⤳ z := fun z hz => hη.specializes (subset_closure hz)
  obtain ⟨z1, hz1U, hz1D⟩ := hU0.inter_open_nonempty U U.isOpen hirr.nonempty
  have hηU0 : η ∈ U0 := (hgen z1 hz1U).mem_open U0.isOpen hz1D
  let ηU : U0.toScheme := ⟨η, hηU0⟩
  let y0' : (φ ⁻¹ᵁ U0).toScheme := (inv (φ ∣_ U0)) ηU
  have hfy : (φ ∣_ U0) y0' = ηU := by
    show (inv (φ ∣_ U0) ≫ (φ ∣_ U0)) ηU = ηU
    rw [IsIso.inv_hom_id]; rfl
  have hy0 : φ y0'.1 = η := by
    rw [← morphismRestrict_base_coe, hfy]
  set y0 : Y := y0'.1 with hy0def
  have hgenY := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.specializes_of_preimage_generic φ U0 hD U η hgen y0' hy0
  have hξ : ∀ z ∈ U, φ y0 ⤳ z := fun z hz => hy0 ▸ hgen z hz
  have hξU : φ y0 ∈ U := by
    obtain ⟨z0, hz0⟩ := hirr.nonempty
    exact (hξ z0 hz0).mem_open U.isOpen hz0
  have hy0V : y0 ∈ φ ⁻¹ᵁ U := hξU
  have hsm : IsIso (φ.stalkMap y0) := by
    have h1 : IsIso (((φ ⁻¹ᵁ U0).ι ≫ φ).stalkMap y0') := by
      rw [← morphismRestrict_ι, Scheme.Hom.stalkMap_comp]
      infer_instance
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (φ.stalkMap ((φ ⁻¹ᵁ U0).ι y0'))
      ((φ ⁻¹ᵁ U0).ι.stalkMap y0') _ h1
  let ψ := Y.presheaf.germ (φ ⁻¹ᵁ U) y0 hy0V ≫ inv (φ.stalkMap y0)
  have hcomp : φ.app U ≫ ψ = X.presheaf.germ U (φ y0) hξU := by
    rw [← cancel_mono (φ.stalkMap y0)]
    simp only [ψ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [Scheme.Hom.germ_stalkMap]
  have hcomp' : ∀ a, ψ (φ.app U a) = X.presheaf.germ U (φ y0) hξU a := fun a => by
    rw [← ConcreteCategory.comp_apply, hcomp]
  have hψ : Function.Injective ψ := by
    intro a b hab
    simp only [ψ, ConcreteCategory.comp_apply] at hab
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.germ_injective_of_generic hy0V hgenY ((ConcreteCategory.bijective_of_isIso _).1 hab)
  let x0 : U := ⟨φ y0, hξU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk (x0 : X)) := TopCat.Presheaf.algebra_section_stalk X.presheaf x0
  obtain ⟨hdom, hfr, hic⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.affine_sections_domain_fractionRing_integrallyClosed hN U hU x0 hξ
  have hgerm : Function.Injective (X.presheaf.germ U (φ y0) hξU) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.germ_injective_of_generic hξU hξ
  constructor
  · intro a b hab
    apply hgerm
    rw [← hcomp', ← hcomp', hab]
  · intro c
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.isIntegral_app_of_universallyClosed φ U hU c
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.isIntegralElem_comp _ ψ.hom hc
    have hk : IsIntegral Γ(X, U) (ψ c) := by
      have hal : ψ.hom.comp (φ.app U).hom = algebraMap Γ(X, U) (X.presheaf.stalk (x0 : X)) := by
        rw [← CommRingCat.hom_comp, hcomp]; rfl
      show (algebraMap Γ(X, U) (X.presheaf.stalk (x0 : X))).IsIntegralElem _
      rw [← hal]
      exact h2
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hk
    refine ⟨b, hψ ?_⟩
    rw [hcomp']
    exact hb

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.exists_affineOpen_bijective_app_of_normal_birational : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperBirationalOverNormalHasBijectiveSections.{u} := by
  intro X Y _ φ _ hN hY ⟨U0, hU0, hiso, hD⟩ x
  obtain ⟨U, hxU, hirr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_irreducible_affineOpen_of_domain_stalk x (hN x).1
  exact ⟨U, hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.bijective_app_of_isIrreducible φ hN U0 hU0 hD U U.2 hirr⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NormalBirationalSections
