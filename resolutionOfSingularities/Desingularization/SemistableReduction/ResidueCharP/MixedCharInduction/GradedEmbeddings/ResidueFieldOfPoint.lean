import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.norm_C RealHahnSeriesField.norm_C_le_one CoeffsInBaseField residueFieldImage
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding integerSubring coeff_zero_eq_of_norm_sub_lt_one coeff_zero_eq_zero_iff coeff_zero_mul coeff_zero_one norm_sub_C_coeff_zero_lt_one
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ]
  [Algebra k (OfResidueField κ)] [Algebra k K]

theorem coeff_zero_apply_teichmullerHom_coeff_zero (g : isometries k (OfResidueField κ)) {z : OfResidueField κ} (hz : ‖z‖ ≤ 1) :
    ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (TeichmullerSeries.teichmullerHom (z.coeff 0))).coeff 0 = ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) z).coeff 0 :=
  (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one (by rw [isometries.norm_map_sub]; exact norm_sub_teichmullerHom_coeff_zero_lt_one hz)).symm

variable (hT : CompatibleResidueGround k₀ k κ)
include hT

noncomputable def residueAlgHom (g : isometries k (OfResidueField κ)) : κ →ₐ[k₀] κ where
  toFun c := ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (TeichmullerSeries.teichmullerHom c)).coeff 0
  map_one' := by rw [map_one, map_one, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_one]
  map_mul' a b := by
    rw [map_mul, map_mul, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul] <;> rw [isometries.norm_apply] <;> exact TeichmullerSeries.norm_teichmullerHom_le_one _
  map_zero' := by simp
  map_add' a b := by
    have h : ‖(g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (TeichmullerSeries.teichmullerHom (a + b)) - (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (TeichmullerSeries.teichmullerHom a + TeichmullerSeries.teichmullerHom b)‖ < 1 := by
      rw [isometries.norm_map_sub, norm_sub_rev]
      exact TeichmullerSeries.norm_teichmullerHom_add_sub_lt_one a b
    rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one h, map_add, coeff_zero_add] <;> rw [isometries.norm_apply] <;> exact TeichmullerSeries.norm_teichmullerHom_le_one _
  commutes' a := by
    have h := hT.norm_algebraMap_residueLift_sub_teichmullerHom_lt_one a
    rw [← isometries.norm_map_sub g, AlgEquiv.commutes] at h
    rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one h, hT.coeff_zero_algebraMap_groundLift]

theorem residueAlgHom_mul (g h : isometries k (OfResidueField κ)) (c : κ) :
    hT.residueAlgHom (g * h) c = hT.residueAlgHom g (hT.residueAlgHom h c) :=
  (coeff_zero_apply_teichmullerHom_coeff_zero g ((isometries.norm_apply h _).trans_le (TeichmullerSeries.norm_teichmullerHom_le_one c))).symm

theorem residueAlgHom_one (c : κ) : hT.residueAlgHom (1 : isometries k (OfResidueField κ)) c = c := TeichmullerSeries.coeff_teichmullerHom_zero c

noncomputable def residueAut : isometries k (OfResidueField κ) →* (κ ≃ₐ[k₀] κ) where
  toFun g := AlgEquiv.ofAlgHom (hT.residueAlgHom g) (hT.residueAlgHom g⁻¹)
    (AlgHom.ext fun c => (hT.residueAlgHom_mul g g⁻¹ c).symm.trans (by rw [mul_inv_cancel]; exact hT.residueAlgHom_one c))
    (AlgHom.ext fun c => (hT.residueAlgHom_mul g⁻¹ g c).symm.trans (by rw [inv_mul_cancel]; exact hT.residueAlgHom_one c))
  map_one' := AlgEquiv.ext hT.residueAlgHom_one
  map_mul' g h := AlgEquiv.ext (hT.residueAlgHom_mul g h)

theorem residueAut_coeff_zero (g : isometries k (OfResidueField κ)) {z : OfResidueField κ} (hz : ‖z‖ ≤ 1) :
    hT.residueAut g (z.coeff 0) = ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) z).coeff 0 := coeff_zero_apply_teichmullerHom_coeff_zero g hz

theorem residueAut_apply (g : isometries k (OfResidueField κ)) (c : κ) :
    hT.residueAut g c = ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (TeichmullerSeries.teichmullerHom c)).coeff 0 := rfl

theorem residueAut_eq_one_of_mem_gradedTrivial {g : isometries k (OfResidueField κ)} (hg : (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ)) : hT.residueAut g = 1 :=
  AlgEquiv.ext fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · have := hg (TeichmullerSeries.teichmullerHom c) (by simpa using hc)
      rw [TeichmullerSeries.norm_teichmullerHom hc] at this
      exact (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one this).trans (TeichmullerSeries.coeff_teichmullerHom_zero c)

theorem residueAut_coeffAut {κ₀ : Type*} [Field κ₀] [Algebra k₀ κ₀] [Algebra κ₀ κ] [IsScalarTower k₀ κ₀ κ]
    (σ : κ ≃ₐ[κ₀] κ) (c : κ) : hT.residueAut (hT.coeffAut σ) c = σ c := by
  rw [residueAut_apply, coeffAut_coeff, TeichmullerSeries.coeff_teichmullerHom_zero]

noncomputable def residueFieldOfPoint (Q : K →ₐ[k] OfResidueField κ) : IntermediateField k₀ κ where
  carrier := residueImage Q
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, ?_⟩ <;> rw [map_mul]
    exacts [(integers κ).mul_mem hf hg, (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hf hg).symm]
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, ?_⟩ <;> rw [map_add]
    exacts [(integers κ).add_mem hf hg, (coeff_zero_add hf hg).symm]
  algebraMap_mem' a := by
    refine ⟨algebraMap k K (hT.residueLift a), ?_, ?_⟩ <;> rw [Q.commutes]
    exacts [hT.norm_algebraMap_residueLift_le_one _, (hT.coeff_zero_algebraMap_groundLift _).symm]
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases h : (Q f).coeff 0 = 0
    · exact ⟨0, by simp, by simp [h]⟩
    have h1 : ‖Q f‖ = 1 := le_antisymm hf (not_lt.1 (mt (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff hf).2 h))
    have h2 : ‖Q f⁻¹‖ ≤ 1 := by rw [map_inv₀, norm_inv, h1, inv_one]
    refine ⟨f⁻¹, h2, inv_eq_of_mul_eq_one_right ?_⟩
    have h3 : f ≠ 0 := by
      rintro rfl
      simp at h
    rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hf h2, ← map_mul, mul_inv_cancel₀ h3, map_one, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_one]

theorem mem_residueFieldOfPoint_iff {Q : K →ₐ[k] OfResidueField κ} {c : κ} :
    c ∈ hT.residueFieldOfPoint Q ↔ ∃ f, ‖Q f‖ ≤ 1 ∧ c = (Q f).coeff 0 := Iff.rfl

omit hT in
theorem coeff_zero_eq_of_hasSameLeadingTerms {P Q : K →ₐ[k] OfResidueField κ} (h : HasSameLeadingTerms P Q) {f : K} (hf : ‖P f‖ ≤ 1) :
    (Q f).coeff 0 = (P f).coeff 0 := by
  by_cases h0 : f = 0
  · simp [h0]
  · exact Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one ((h f h0).trans_le hf)

theorem residueFieldOfPoint_le_of_hasSameLeadingTerms {P Q : K →ₐ[k] OfResidueField κ} (h : HasSameLeadingTerms P Q) : hT.residueFieldOfPoint P ≤ hT.residueFieldOfPoint Q := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, by rwa [h.norm_eq], (coeff_zero_eq_of_hasSameLeadingTerms h hf).symm⟩

theorem residueFieldOfPoint_eq_of_hasSameLeadingTerms {P Q : K →ₐ[k] OfResidueField κ} (h : HasSameLeadingTerms P Q) : hT.residueFieldOfPoint P = hT.residueFieldOfPoint Q :=
  le_antisymm (hT.residueFieldOfPoint_le_of_hasSameLeadingTerms h) (hT.residueFieldOfPoint_le_of_hasSameLeadingTerms h.symm)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
