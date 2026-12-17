import Desingularization.FunctorialResolution.RelativeNormalization.Injectivity
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

namespace Desingularization.FunctorialResolution.Ingredients

open Desingularization.FunctorialResolution.RelativeNormalization

private lemma isIso_of_forall_affine_app_bijective {A B : Scheme.{u}} (g : A ⟶ B) [IsAffineHom g]
    (h : ∀ W : B.affineOpens, Function.Bijective (g.app W)) : IsIso g := by
  show MorphismProperty.isomorphisms Scheme g
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun W : B.affineOpens ↦ (W : B.Opens))
    (iSup_affineOpens_eq_top B) fun W ↦ ?_
  have : IsAffine (g ⁻¹ᵁ (W : B.Opens)) := W.2.preimage g
  have : IsAffine (W : B.Opens) := W.2
  have happ : IsIso (g ∣_ (W : B.Opens)).appTop := by
    rw [morphismRestrict_appTop, eqToHom_op, eqToHom_map]
    refine IsIso.comp_isIso' ?_ ?_
    · have key : ∀ V : B.Opens, V = W → IsIso (g.app V) := by
        rintro V rfl
        exact (ConcreteCategory.isIso_iff_bijective _).mpr (h W)
      exact key _ (Scheme.Opens.ι_image_top _)
    · generalize_proofs
      exact (eqToIso (by assumption)).isIso_hom
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (arrowIsoSpecΓOfIsAffine _)).mpr
      (inferInstanceAs (IsIso (Spec.map (g ∣_ (W : B.Opens)).appTop)))

theorem relative_normalization : NormalizationDescIsIsoOfBirational.{u} := by
  intro X N S τ ν _ _ _ _ _ _ hN hU
  obtain ⟨U, hUd, hUi, hUpre⟩ := hU
  have hinj : ∀ W : N.affineOpens, Function.Injective (τ.app W) :=
    fun W ↦ app_injective τ hN U hUd W
  have hint : ∀ (W : N.affineOpens) (b : Γ(X, τ ⁻¹ᵁ (W : N.Opens))),
      (τ.app W).hom.IsIntegralElem b → ∃ d, τ.app W d = b :=
    fun W b hb ↦ mem_range_of_isIntegralElem τ hN U hUd hUpre W b hb
  have ht := Scheme.Hom.toNormalization_normalizationDesc (τ ≫ ν) τ ν rfl
  set t := (τ ≫ ν).toNormalization
  set g := Scheme.Hom.normalizationDesc (τ ≫ ν) τ ν rfl
  rw [← ht] at hinj hint
  apply isIso_of_forall_affine_app_bijective
  intro W
  
  have hWpre : IsAffineOpen (g ⁻¹ᵁ (W : N.Opens)) := W.2.preimage g
  have htinj : Function.Injective (t.app (g ⁻¹ᵁ (W : N.Opens))) := by
    have hk := Scheme.Hom.ker_apply t ⟨_, hWpre⟩
    rw [Scheme.Hom.ker_toNormalization, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] at hk
    exact (RingHom.injective_iff_ker_eq_bot _).mpr hk.symm
  refine ⟨fun a b hab ↦ hinj W ?_, fun y ↦ ?_⟩
  · change t.app _ (g.app W a) = t.app _ (g.app W b)
    rw [hab]
  · have hy : (g.app W).hom.IsIntegralElem y := IsIntegralHom.isIntegral_app g W W.2 y
    obtain ⟨d, hd⟩ := hint W _ (hy.map (t.app (g ⁻¹ᵁ (W : N.Opens))).hom)
    exact ⟨d, htinj hd⟩

end Desingularization.FunctorialResolution.Ingredients
