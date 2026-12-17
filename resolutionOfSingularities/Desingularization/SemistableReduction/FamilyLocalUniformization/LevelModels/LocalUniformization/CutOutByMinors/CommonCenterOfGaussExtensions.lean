import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.CutOutByMinors.GaussNormOnAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DescendedRegularChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenamingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne
universe u

theorem existsCommonCenterOfGaussExtensions {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties vk) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk)
    (hGa : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions vk := by
  intro K K' _ _ _ _ σ _ s η η₁ R τ i v c η' η₁' hη hη₁ hRpt hcen hcen₁ hτ hk hlev hga hV hc hGE hGE₁
  classical
  have hR' : η'.R = ⊤ := ((hG.top hV hGE fun a => (hc a).1).1).2 hη
  have hR₁' : η₁'.R = ⊤ := ((hG.top hV hGE₁ fun a => (hc a).1).1).2 hη₁
  have hc' : ∀ a, 0 < c a ∧ c a ≤ 1 := fun a => ⟨(hc a).1, (hc a).2.le⟩
  set B := Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v) with hBdef
  have hB1 := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.toFun_le_one_of_mem_adjoin hGE hc' hR' hcen
  have hB1₁ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.toFun_le_one_of_mem_adjoin hGE₁ hc' hR₁' hcen₁
  have hcen' : η'.HasCenter (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.hasCenter_localizationNormOne hB1
  have hcen₁'' : η₁'.HasCenter (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η₁' hR₁' B) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.hasCenter_localizationNormOne hB1₁
  have heq : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B = Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η₁' hR₁' B := by
    ext x
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.mem_localizationNormOne, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.mem_localizationNormOne]
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.toFun_eq_one_iff_of_isGaussExtension hη hη₁ hR' hR₁' hc hcen hcen₁ hGE hGE₁ hh).1 h1, rfl⟩
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.toFun_eq_one_iff_of_isGaussExtension hη hη₁ hR' hR₁' hc hcen hcen₁ hGE hGE₁ hh).2 h1, rfl⟩
  have hcen₁' : η₁'.HasCenter (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := by rw [heq]; exact hcen₁''
  have hloc' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.isLocalSubalgebra_of_hasCenter hcen' hR'
  have hlocOf : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf B (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := by
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.le_localizationNormOne, fun x hx => ?_⟩
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
    refine ⟨g, hg, h, hh, ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.le_localizationNormOne hh, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.ne_zero_of_toFun_eq_one h1, ?_⟩, rfl⟩
    exact ⟨1, B.one_mem, h, hh, h1, (one_div h).symm⟩
  have hspec : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B := hB.spec_iff.2 ⟨hloc', hlocOf⟩
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes.isPoint_of_isLocalizationOf_adjoin (i := i) (v := v) hB hV hRpt hloc' hlocOf
  obtain ⟨τ', hτ', hE⟩ := (hG.extM hV).1 τ hτ
  have hkB : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ' (B : Set K') := by
    refine hK.kadjoin τ' (B := B) (S := i '' (R : Set K) ∪ Set.range v) (fun f hf => ?_)
    rcases hf with ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
    · intro d; rw [hE.1]; exact Algebra.subset_adjoin (Or.inl ⟨_, hk a ha d, rfl⟩)
    · intro d; rw [hE.2, coeff_C]; split_ifs
      · exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
      · exact B.zero_mem
  have hkR' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ' (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B : Set K') := hK.kloc τ' hτ' hkB hlocOf
  have hiR : i '' (R : Set K) ⊆ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B := fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.le_localizationNormOne (Algebra.subset_adjoin (Or.inl hx))
  have hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) (R.map (i.restrictScalars vk.integer)) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR ⟨r, hr, rfl⟩
    · obtain ⟨hx1, hnu⟩ := hx
      obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR ⟨r, hr, rfl⟩, fun hU => ?_⟩
      have hrU : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R r := fun hu => hnu ⟨hx1, (map_ne_zero i).2 hu.2.1, by
        rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨r⁻¹, hu.2.2, rfl⟩⟩
      have hlt : η.v r < 1 := (hcen.2 r hr).2.2 hrU
      rw [hGE.1.2] at hlt
      exact (hcen'.2 (i r) (hiR ⟨r, hr, rfl⟩)).2.1 hlt hU
  have hlev' : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries vk ⇑τ' := by
    obtain ⟨K₀, hK₀, hc₀⟩ := hlev
    refine Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure hV hτ' hK₀ (fun f hf d => ?_) (fun a d => ?_)
    · rw [hE.1]; exact Subfield.subset_closure (Or.inl ⟨_, hc₀ f hf d, rfl⟩)
    · rw [hE.2, coeff_C]; split_ifs
      · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
      · exact Subfield.zero_mem _
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B, τ', hpt, hcen', hcen₁', hspec, hdom, hτ', hE, hkR', ?_, hlev'⟩
  have hSN1 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsBoundedMulSeminorm (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) η₁'.v := hGa.isBoundedMulSeminorm_toFun_of_hasCenter hcen₁'
  have hSN' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsBoundedMulSeminorm (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne.localizationNormOne η' hR' B) η'.v := hGa.isBoundedMulSeminorm_toFun_of_hasCenter hcen'
  have hSN2 := hGa.gaussNorm_comp_isBoundedMulSeminorm τ' (Or.inl hpt) hlev' hSN' hkR'
  intro f hf
  exact hGa.loc_ext hspec hSN1 hSN2
    (fun g hg => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions.toFun_eq_gaussNorm_of_mem_adjoin hη hη₁ hR' hR₁' hc hcen hGE hGE₁ τ τ' hk hga hE hg) f hf

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups
