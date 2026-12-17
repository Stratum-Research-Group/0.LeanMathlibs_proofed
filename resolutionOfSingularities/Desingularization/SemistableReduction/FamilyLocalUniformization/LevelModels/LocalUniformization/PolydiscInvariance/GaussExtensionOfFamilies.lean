import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExtendedPresentations
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.RestrictionsAndCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem familyExtendsToGaussExtension_of_gaussExtensionProperties (hG : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties vk) (hSeparableAlgebraicityOfWords : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords vk) (hML : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormBoundOfNonunitsAtLocalization vk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FamilyExtendsToGaussExtension vk := by
  intro K K' _ _ _ _ s η η' i v c R₀ S p τ' hV hGE hc hη hloc hEss hcen hM hFam hE
  have hR' : η'.R = ⊤ := ((hG.top hV hGE fun a => (hc a).1).1).2 hη
  have hid : ∀ f, constantCoeff (τ' f) = f := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isDeformationMap_of_isExtensionFixing hV p.id0 τ' hE
  have hT : τ' (i p.T) = C (i p.T) := by
    ext d
    rw [hE.1, p.expansion_radius, coeff_C, coeff_C]
    split_ifs <;> simp
  have hB1 := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.toFun_le_one_of_mem_adjoin hGE hc hR' hcen
  have hEss' := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.isLocalRingOfFiniteTypeModel_localizationNormOne hV hGE hc hR' hcen hEss
  set B := Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v) with hBdef
  have hcen' : η'.HasCenter (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.hasCenter_localizationNormOne hB1
  have hloc' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.isLocalSubalgebra_of_hasCenter hcen' hR'
  have hiR : i '' (R₀ : Set K) ⊆ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B := fun x hx =>
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.le_localizationNormOne (Algebra.subset_adjoin (Or.inl hx))
  have hvR : ∀ a, v a ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B := fun a =>
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.le_localizationNormOne (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hDom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) (R₀.map (i.restrictScalars vk.integer)) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR ⟨r, hr, rfl⟩
    · obtain ⟨hx1, hnu⟩ := hx
      obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR ⟨r, hr, rfl⟩, fun hU => ?_⟩
      have hrU : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ r := fun hu => hnu ⟨hx1, (map_ne_zero i).2 hu.2.1, by
        rw [← map_inv₀]
        exact Subalgebra.mem_map.2 ⟨r⁻¹, hu.2.2, rfl⟩⟩
      have hlt : η.v r < 1 := (hcen.2 r hr).2.2 hrU
      rw [hGE.1.2] at hlt
      exact (hcen'.2 (i r) (hiR ⟨r, hr, rfl⟩)).2.1 hlt hU
  obtain ⟨p', hI, hgrp⟩ := (hG.extM hV).2 p
  refine ⟨hid, hT, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.mapsFieldOfDefinitionToPowerSeries_of_extendsPresentation hV p τ' hE p' hI, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B, hloc', hcen',
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.nonunitsBoundedAwayFromOne_of_isLocalRingOfFiniteTypeModel hML hEss' hcen', hEss',
    ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.hasGroupLaw_of_extendsPresentationFixingVars hV p τ' hid hT hE p' hI (hgrp hFam.grp), ?_, ?_, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.isFractionSubalgebra_adjoin hV hFam.frac,
      hSeparableAlgebraicityOfWords.car_ext i v p.τ τ' hE hloc' hDom hvR hFam.car hV⟩, hiR, hvR, ?_⟩
  · show η'.v (i p.T) ≤ 1
    rw [← hGE.1.2]
    exact hFam.T_le
  · exact (hG.invariantWithRadius_iff p.τ τ' hV hGE (fun a => (hc a).1.le) (fun _ => zero_le_one) p.id0 hE).2 hFam.isInvariantUnderUnitPolydisc
  · intro R hR hiR' hvR'
    refine Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne_le hR (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨a, rfl⟩)
    · exact hiR' hx
    · exact hvR' a

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
