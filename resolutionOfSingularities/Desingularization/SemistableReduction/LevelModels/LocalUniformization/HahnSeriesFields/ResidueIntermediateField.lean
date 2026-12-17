import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueFieldOfPoint
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass

variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k₀ κ] [Algebra k₀ k]
  [Algebra k (RealHahnSeriesField κ)] [Algebra k K]

theorem coeff_zero_apply_C_coeff_zero (g : isometries k (RealHahnSeriesField κ)) {z : RealHahnSeriesField κ} (hz : ‖z‖ ≤ 1) :
    ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (RealHahnSeriesField.C (z.coeff 0))).coeff 0 = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) z).coeff 0 :=
  (coeff_zero_eq_of_norm_sub_lt_one (by rw [isometries.norm_map_sub]; exact norm_sub_C_coeff_zero_lt_one hz)).symm

variable (hT : CoeffsInBaseField k₀ k κ)
include hT

noncomputable def residueAlgHom (g : isometries k (RealHahnSeriesField κ)) : κ →ₐ[k₀] κ where
  toFun c := ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (RealHahnSeriesField.C c)).coeff 0
  map_one' := by rw [map_one, map_one, coeff_zero_one]
  map_mul' a b := by
    rw [map_mul, map_mul, coeff_zero_mul] <;> rw [isometries.norm_apply] <;> exact RealHahnSeriesField.norm_C_le_one _
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add, RealHahnSeriesField.coeff_add]
  commutes' a := by
    rw [← hT.const, AlgEquiv.commutes, hT.const, RealHahnSeriesField.coeff_C_zero]

theorem residueAlgHom_mul (g h : isometries k (RealHahnSeriesField κ)) (c : κ) :
    hT.residueAlgHom (g * h) c = hT.residueAlgHom g (hT.residueAlgHom h c) :=
  (coeff_zero_apply_C_coeff_zero g ((isometries.norm_apply h _).trans_le (RealHahnSeriesField.norm_C_le_one c))).symm

theorem residueAlgHom_one (c : κ) : hT.residueAlgHom (1 : isometries k (RealHahnSeriesField κ)) c = c := RealHahnSeriesField.coeff_C_zero c

noncomputable def residueAutHom : isometries k (RealHahnSeriesField κ) →* (κ ≃ₐ[k₀] κ) where
  toFun g := AlgEquiv.ofAlgHom (hT.residueAlgHom g) (hT.residueAlgHom g⁻¹)
    (AlgHom.ext fun c => (hT.residueAlgHom_mul g g⁻¹ c).symm.trans (by rw [mul_inv_cancel]; exact hT.residueAlgHom_one c))
    (AlgHom.ext fun c => (hT.residueAlgHom_mul g⁻¹ g c).symm.trans (by rw [inv_mul_cancel]; exact hT.residueAlgHom_one c))
  map_one' := AlgEquiv.ext hT.residueAlgHom_one
  map_mul' g h := AlgEquiv.ext (hT.residueAlgHom_mul g h)

theorem residueAutHom_coeff_zero (g : isometries k (RealHahnSeriesField κ)) {z : RealHahnSeriesField κ} (hz : ‖z‖ ≤ 1) :
    hT.residueAutHom g (z.coeff 0) = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) z).coeff 0 := coeff_zero_apply_C_coeff_zero g hz

theorem residueAutHom_apply (g : isometries k (RealHahnSeriesField κ)) (c : κ) :
    hT.residueAutHom g c = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (RealHahnSeriesField.C c)).coeff 0 := rfl

theorem residueAutHom_eq_one_of_mem_gradedTrivial {g : isometries k (RealHahnSeriesField κ)} (hg : (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ)) : hT.residueAutHom g = 1 :=
  AlgEquiv.ext fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · have := hg (RealHahnSeriesField.C c) (by simpa using hc)
      rw [RealHahnSeriesField.norm_C hc] at this
      exact (coeff_zero_eq_of_norm_sub_lt_one this).trans (RealHahnSeriesField.coeff_C_zero c)

theorem residueAutHom_coeffAction {κ₀ : Type*} [Field κ₀] [Algebra k₀ κ₀] [Algebra κ₀ κ] [IsScalarTower k₀ κ₀ κ]
    (σ : κ ≃ₐ[κ₀] κ) (c : κ) : hT.residueAutHom (hT.coeffAction σ) c = σ c := by
  rw [residueAutHom_apply, coeff_coeffAction_apply, RealHahnSeriesField.coeff_C_zero]

noncomputable def residueIntermediateField (Q : K →ₐ[k] RealHahnSeriesField κ) : IntermediateField k₀ κ where
  carrier := residueFieldImage Q
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, ?_⟩ <;> rw [map_mul]
    exacts [(integerSubring κ).mul_mem hf hg, (coeff_zero_mul hf hg).symm]
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, ?_⟩ <;> rw [map_add]
    exacts [(integerSubring κ).add_mem hf hg, (RealHahnSeriesField.coeff_add _ _ _).symm]
  algebraMap_mem' a := by
    refine ⟨algebraMap k K (algebraMap k₀ k a), ?_, ?_⟩ <;> rw [Q.commutes, hT.const]
    exacts [RealHahnSeriesField.norm_C_le_one _, (RealHahnSeriesField.coeff_C_zero _).symm]
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases h : (Q f).coeff 0 = 0
    · exact ⟨0, by simp, by simp [h]⟩
    have h1 : ‖Q f‖ = 1 := le_antisymm hf (not_lt.1 (mt (coeff_zero_eq_zero_iff hf).2 h))
    have h2 : ‖Q f⁻¹‖ ≤ 1 := by rw [map_inv₀, norm_inv, h1, inv_one]
    refine ⟨f⁻¹, h2, inv_eq_of_mul_eq_one_right ?_⟩
    have h3 : f ≠ 0 := by
      rintro rfl
      simp at h
    rw [← coeff_zero_mul hf h2, ← map_mul, mul_inv_cancel₀ h3, map_one, coeff_zero_one]

theorem mem_residueIntermediateField_iff {Q : K →ₐ[k] RealHahnSeriesField κ} {c : κ} :
    c ∈ hT.residueIntermediateField Q ↔ ∃ f, ‖Q f‖ ≤ 1 ∧ c = (Q f).coeff 0 := Iff.rfl

omit hT in
theorem coeff_zero_eq_of_hasSameLeadingTerms {P Q : K →ₐ[k] RealHahnSeriesField κ} (h : HasSameLeadingTerms P Q) {f : K} (hf : ‖P f‖ ≤ 1) :
    (Q f).coeff 0 = (P f).coeff 0 := by
  by_cases h0 : f = 0
  · simp [h0]
  · exact coeff_zero_eq_of_norm_sub_lt_one ((h f h0).trans_le hf)

theorem residueIntermediateField_le_of_hasSameLeadingTerms {P Q : K →ₐ[k] RealHahnSeriesField κ} (h : HasSameLeadingTerms P Q) : hT.residueIntermediateField P ≤ hT.residueIntermediateField Q := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, by rwa [h.norm_eq], (coeff_zero_eq_of_hasSameLeadingTerms h hf).symm⟩

theorem residueIntermediateField_eq_of_hasSameLeadingTerms {P Q : K →ₐ[k] RealHahnSeriesField κ} (h : HasSameLeadingTerms P Q) : hT.residueIntermediateField P = hT.residueIntermediateField Q :=
  le_antisymm (hT.residueIntermediateField_le_of_hasSameLeadingTerms h) (hT.residueIntermediateField_le_of_hasSameLeadingTerms h.symm)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
