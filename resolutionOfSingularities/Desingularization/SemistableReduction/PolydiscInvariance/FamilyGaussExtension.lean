import Desingularization.SemistableReduction.PolydiscInvariance.GroupLawOfFixing
import Desingularization.SemistableReduction.PolydiscInvariance.Deformations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
universe u

variable (k : Type u) [Field k]

theorem familyExtendsToGaussExtension_of_gaussExtensionProperties (hG : GaussExtensionProperties k) (hAW : CarriedDeformationsSeparablyAlgebraic k) : FamilyExtendsToGaussExtension k := by
  intro K K' _ _ _ _ s η η' i v c R₀ S p τ' hV hGE hc hη hloc hcen hM hFam hE
  have hR' : η'.R = ⊤ := ((hG.top hV hGE fun a => (hc a).1).1).2 hη
  have hid : ∀ f, constantCoeff (τ' f) = f := ScaledDeformation.isDeformation_of_ext hV p.id0 τ' hE
  have hT : τ' (i p.T) = C (i p.T) := by
    ext d; rw [hE.1, p.expand_radius, coeff_C, coeff_C]; split_ifs <;> simp
  have hB1 := toFun_le_one_of_mem_adjoin hGE hc hR' hcen
  obtain ⟨c', hc'1, hc'b⟩ := exists_lt_one_toFun_le_of_mem_adjoin hGE hc hη hR' hcen hM
  set B := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) with hBdef
  have hcen' : η'.HasCenter (localizationNormOne η' hR' B) := hasCenter_localizationNormOne hB1
  have hloc' : IsLocalSubalgebra (localizationNormOne η' hR' B) := isLocalSubalgebra_of_hasCenter hcen' hR'
  have hiR : i '' (R₀ : Set K) ⊆ localizationNormOne η' hR' B :=
    fun x hx => le_localizationNormOne (Algebra.subset_adjoin (Or.inl hx))
  have hvR : ∀ a, v a ∈ localizationNormOne η' hR' B :=
    fun a => le_localizationNormOne (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hDom : Desingularization.LogRegularModels.Dominates (localizationNormOne η' hR' B) (R₀.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR ⟨r, hr, rfl⟩
    · obtain ⟨hx1, hnu⟩ := hx
      obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR ⟨r, hr, rfl⟩, fun hU => ?_⟩
      have hrU : ¬ Desingularization.LogRegularModels.IsUnitIn R₀ r := fun hu => hnu ⟨hx1, (map_ne_zero i).2 hu.2.1, by
        rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨r⁻¹, hu.2.2, rfl⟩⟩
      have hlt : η.v r < 1 := (hcen.2 r hr).2.2 hrU
      rw [hGE.1.2] at hlt
      exact (hcen'.2 (i r) (hiR ⟨r, hr, rfl⟩)).2.1 hlt hU
  obtain ⟨p', hI, hgrp⟩ := (hG.extM hV).2 p
  refine ⟨hid, hT, localizationNormOne η' hR' B, hloc', hcen', maximalIdealNormBounded_localizationNormOne hB1 hc'1 hc'b,
    ⟨isGroupLaw_of_inducesFixing hV p τ' hid hT hE p' hI (hgrp hFam.grp), ?_, ?_, spansFractionField_adjoin hV hFam.frac,
      hAW.car_ext i v p.τ τ' hE hloc' hDom hvR hFam.car⟩, hiR, hvR, ?_⟩
  · show η'.v (i p.T) ≤ 1
    rw [← hGE.1.2]; exact hFam.T_le
  · exact (hG.invariantRadius_iff p.τ τ' hV hGE (fun a => (hc a).1.le) (fun _ => zero_le_one) p.id0 hE).2 hFam.fixes_valuation
  · intro R hR hiR' hvR'
    refine localizationNormOne_le hR (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨a, rfl⟩)
    · exact hiR' hx
    · exact hvR' a

end Desingularization.SemistableReduction.CubeTranslations
