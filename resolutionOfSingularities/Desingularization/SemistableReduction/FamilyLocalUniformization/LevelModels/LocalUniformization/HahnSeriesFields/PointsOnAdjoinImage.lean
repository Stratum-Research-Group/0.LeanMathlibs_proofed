import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.LetterMoveOnSecondChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubringScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) : ‖a‖ ≤ 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hb)

theorem norm_lt_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ < 1) (h : ‖a - b‖ < 1) : ‖a‖ < 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hb)

theorem norm_eq_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ = 1) (h : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hb]; exact h.ne), hb]
  exact max_eq_right h.le

section
variable {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (H₀ : Finset L) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)

theorem adjoin_le_comap (hT : ∀ h ∈ H₀, φ h ∈ T) : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L) ≤ T.comap (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
  Algebra.adjoin_le fun h hh => hT h hh

noncomputable def restrictToAdjoin (hT : ∀ h ∈ H₀, φ h ∈ T) : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] T :=
  ((φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).val).codRestrict T fun x => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT x.2

noncomputable def adjoinEquivMap : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L) ≃ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
  Subalgebra.equivMapOfInjective _ (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) ϑ.toRingHom.injective

theorem coe_adjoinEquivMap_apply (x : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)) : ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀ x : Ω)) = ϑ x := rfl

noncomputable def pointOnImage (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) :
    (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
  (Γ.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.restrictToAdjoin φ H₀ T hT)).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀).symm.toAlgHom

theorem pointOnImage_adjoinEquivMap (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (x : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.pointOnImage φ ϑ H₀ T hT Γ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀ x) = Γ ⟨φ x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT x.2⟩ := by
  show Γ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.restrictToAdjoin φ H₀ T hT ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀).symm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀ x))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem norm_pointOnImage_sub_lt_one (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1) (b : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))) :
    ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.pointOnImage φ ϑ H₀ T hT Γ b - b‖ < 1 := by
  obtain ⟨x, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀).surjective b
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.pointOnImage_adjoinEquivMap, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.coe_adjoinEquivMap_apply]
  exact hΓ _ _

end

section
variable {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (H₀ : Finset L) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)

theorem map_adjoin_eq_adjoin_image : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L)) :=
  by rw [AlgHom.map_adjoin]; rfl

theorem ring_eq_centerSubalgebra_map_adjoin {K : IntermediateField k Ω} (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K)
    (hC' : (C'.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L)))) :
    C'.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))) :=
  SetLike.coe_injective (by rw [hC', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.map_adjoin_eq_adjoin_image]; rfl)

theorem exists_ring_point_near_of_near {K : IntermediateField k Ω} (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K)
    (hC' : (C'.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L))))
    (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1) :
    ∃ π₂ : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f : C'.R, ‖π₂ f - f‖ < 1) ∧
      ∀ (f : L) (hf : φ f ∈ T) (hR : ϑ f ∈ C'.R), π₂ ⟨ϑ f, hR⟩ = Γ ⟨φ f, hf⟩ := by
  classical
  set B := (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L)).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) with hBdef
  have hRB : C'.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.ring_eq_centerSubalgebra_map_adjoin ϑ H₀ C' hC'
  have hπ₁ : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B, ‖(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B).val f‖ ≤ 1 := fun f => by
    have hf : (f : Ω) ∈ C'.R := by rw [hRB]; exact f.2
    exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.norm_le_one_and_mem_of_mem_ring C' hf).1
  obtain ⟨φ', hφ'e, hφ'n⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_extension_to_centerSubalgebra ((Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B).val) hπ₁ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.pointOnImage φ ϑ H₀ T hT Γ)
    (fun f => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.norm_pointOnImage_sub_lt_one φ ϑ H₀ T hT Γ hΓ f)
  refine ⟨φ'.comp (Subalgebra.equivOfEq _ _ hRB).toAlgHom, fun f => ?_, fun f hf hR => ?_⟩
  · exact hφ'n ⟨f, hRB ▸ f.2⟩
  · have hc : ϑ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := hRB ▸ hR
    obtain ⟨g, h, hh, hq⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_eq_div_of_mem_centerSubalgebra hc
    obtain ⟨x, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀).surjective g
    obtain ⟨y, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoinEquivMap ϑ H₀).surjective h
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.coe_adjoinEquivMap_apply] at hh
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.coe_adjoinEquivMap_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.coe_adjoinEquivMap_apply] at hq
    have hy0 : ϑ (y : L) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ne_zero_of_norm_eq_one hh
    have hfy : f * y = x := by
      apply ϑ.toRingHom.injective
      show ϑ (f * y) = ϑ x
      rw [map_mul, hq, div_mul_cancel₀ _ hy0]
    have hΓy : ‖Γ ⟨φ y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT y.2⟩‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.norm_eq_one_of_norm_sub_lt_one hh (hΓ _ _)
    have hΓy0 : Γ ⟨φ y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT y.2⟩ ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ne_zero_of_norm_eq_one hΓy
    have e1 : Γ ⟨φ f, hf⟩ * Γ ⟨φ y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT y.2⟩ = Γ ⟨φ x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT x.2⟩ := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show φ f * φ y = φ x
      rw [← map_mul, hfy]
    have e2 : φ' ⟨ϑ f, hc⟩ * Γ ⟨φ y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT y.2⟩ = Γ ⟨φ x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.adjoin_le_comap φ H₀ T hT x.2⟩ := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.pointOnImage_adjoinEquivMap φ ϑ H₀ T hT Γ y, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.pointOnImage_adjoinEquivMap φ ϑ H₀ T hT Γ x, ← hφ'e, ← hφ'e, ← map_mul]
      congr 1
      apply Subtype.ext
      show ϑ f * ϑ y = ϑ x
      rw [hq, div_mul_cancel₀ _ hy0]
    show φ' ⟨ϑ f, _⟩ = _
    exact mul_right_cancel₀ hΓy0 (e2.trans e1.symm)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_point_localHenselization_of_near [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ϑ.fieldRange) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R) (H₀ : Finset L)
    (hC' : (C'.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L))))
    (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1)
    (hx : ∀ i, ∃ (f : L) (hf : φ f ∈ T), ϑ f = C'.x i ∧ ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < ‖ϑ f‖) :
    ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) S C'.x π ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] π ∧
      ∀ (f : L) (hf : φ f ∈ T) (z : S), (z : Ω) = ϑ f → ϑ f ∈ C'.R → π z = Γ ⟨φ f, hf⟩ := by
  classical
  obtain ⟨π₂, hπ₂n, hπ₂v⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.exists_ring_point_near_of_near φ ϑ H₀ T C' hC' hT Γ hΓ
  have hle : C'.R ≤ S := fun f hf => by
    have : f ∈ (S : Set Ω) := by rw [hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.mem_localHenselization_of_mem_ring C' hf
    exact this
  have hLH := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartPointsExtendToHenselization_of_isGround (k := k) (Ω := Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartSubringScaling.isGround_of_isLargeExtension hB) ϑ.fieldRange C' S hle hS
  have hpt2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint C'.R ![] π₂ :=
    ⟨fun f => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.norm_le_one_of_norm_sub_lt_one (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.norm_le_one_and_mem_of_mem_ring C' f.2).1 (hπ₂n f), fun h => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.norm_lt_one_of_norm_sub_lt_one h (hπ₂n f)⟩,
      fun i => Fin.elim0 i⟩
  obtain ⟨π', ⟨hπ'pt, hπ'e⟩, -⟩ := hLH.1 π₂ hpt2
  have hS1 : ∀ z : S, ‖(z : Ω)‖ ≤ 1 := fun z => by
    obtain ⟨F, z₀, hz, -, -⟩ := hLH.2.2 z
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.PointOnImage.norm_le_one_of_norm_sub_lt_one (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.norm_le_one_and_mem_of_mem_ring C' z₀.2).1 hz
  have hSpt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f, id⟩, fun i => Fin.elim0 i⟩
  have hR' : ∀ f : C'.R, π' ⟨f, hle f.2⟩ = π₂ f := fun f => by rw [← hπ'e]; rfl
  have hcl : ∀ f : S, ‖π' f - f‖ < 1 := fun f => by
    have h := hLH.2.1 π' hπ'pt S.val hSpt (fun g => by
      show ‖(g : Ω) - π' ⟨g, hle g.2⟩‖ < 1
      rw [hR', norm_sub_rev]; exact hπ₂n g) f
    rw [norm_sub_rev]; exact h
  have hlast : ∀ (f : L) (hf : φ f ∈ T) (z : S), (z : Ω) = ϑ f → ϑ f ∈ C'.R → π' z = Γ ⟨φ f, hf⟩ := by
    intro f hf z hz hR
    have e : z = ⟨ϑ f, hle hR⟩ := Subtype.ext hz
    rw [e, ← hπ₂v f hf hR, ← hR' ⟨ϑ f, hR⟩]
  have key : ∀ a b : Ω, ‖a‖ < ‖b‖ → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω a < Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω b := fun a b h => by
    show NormedField.valuation a < NormedField.valuation b
    rw [NormedField.valuation_apply, NormedField.valuation_apply]
    exact_mod_cast h
  refine ⟨π', ⟨fun f => ?_, fun i f hf => ?_⟩, hπ'pt, hlast⟩
  · have := key (π' f - f) 1 (by rw [norm_one]; exact hcl f)
    rwa [map_one] at this
  · obtain ⟨g, hg, hgx, hgn⟩ := hx i
    have hR : ϑ g ∈ C'.R := hgx ▸ (C'.x_mem i).1
    rw [hlast g hg f (hf.trans hgx.symm) hR, hf, ← hgx]
    exact key _ _ hgn

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
