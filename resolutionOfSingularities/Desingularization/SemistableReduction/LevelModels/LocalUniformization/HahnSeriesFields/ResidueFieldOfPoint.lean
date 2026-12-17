import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BasePointStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldSphericallyComplete
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

theorem coeff_zero_eq_of_norm_sub_lt_one {x y : RealHahnSeriesField κ} (h : ‖x - y‖ < 1) : x.coeff 0 = y.coeff 0 := by
  have := RealHahnSeriesField.norm_lt_one_iff.1 h 0 le_rfl
  rwa [RealHahnSeriesField.coeff_sub, sub_eq_zero] at this

theorem norm_sub_lt_one_of_coeff_zero_eq {x y : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x.coeff 0 = y.coeff 0) :
    ‖x - y‖ < 1 := RealHahnSeriesField.norm_lt_one_iff.2 fun δ hδ => by
  rw [RealHahnSeriesField.coeff_sub]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [RealHahnSeriesField.norm_le_one_iff.1 hx δ hδ, RealHahnSeriesField.norm_le_one_iff.1 hy δ hδ, sub_zero]
  · rw [h, sub_self]

theorem coeff_zero_eq_zero_iff {x : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) : x.coeff 0 = 0 ↔ ‖x‖ < 1 :=
  ⟨fun h => by simpa using norm_sub_lt_one_of_coeff_zero_eq (y := 0) hx (by simp) h,
    fun h => RealHahnSeriesField.norm_lt_one_iff.1 h 0 le_rfl⟩

theorem norm_sub_C_coeff_zero_lt_one {x : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) : ‖x - RealHahnSeriesField.C (x.coeff 0)‖ < 1 :=
  norm_sub_lt_one_of_coeff_zero_eq hx (RealHahnSeriesField.norm_C_le_one _) (RealHahnSeriesField.coeff_C_zero _).symm

theorem coeff_zero_mul {x y : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [← RealHahnSeriesField.coeff_C_zero (x.coeff 0 * y.coeff 0), map_mul]
  refine coeff_zero_eq_of_norm_sub_lt_one (norm_sub_lt_of_lt_of_lt (b := x * RealHahnSeriesField.C (y.coeff 0)) ?_ ?_)
  · rw [← mul_sub, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) (norm_sub_C_coeff_zero_lt_one hy)
  · rw [← sub_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_sub_C_coeff_zero_lt_one hx) (RealHahnSeriesField.norm_C_le_one _)

theorem coeff_zero_one : (1 : RealHahnSeriesField κ).coeff 0 = 1 := by
  rw [← map_one RealHahnSeriesField.C, RealHahnSeriesField.coeff_C_zero]

variable (κ) in
def integerSubring : Subring (RealHahnSeriesField κ) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := norm_one.le
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

noncomputable def residueMap : integerSubring κ →+* κ where
  toFun x := x.1.coeff 0
  map_one' := coeff_zero_one
  map_mul' x y := coeff_zero_mul x.2 y.2
  map_zero' := rfl
  map_add' _ _ := RealHahnSeriesField.coeff_add _ _ _

theorem coeff_zero_apply_C_coeff_zero (g : isometries k (RealHahnSeriesField κ)) {z : RealHahnSeriesField κ} (hz : ‖z‖ ≤ 1) :
    ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (RealHahnSeriesField.C (z.coeff 0))).coeff 0 = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) z).coeff 0 :=
  (coeff_zero_eq_of_norm_sub_lt_one (by rw [isometries.norm_map_sub]; exact norm_sub_C_coeff_zero_lt_one hz)).symm

noncomputable def residueAlgHom (g : isometries k (RealHahnSeriesField κ)) : κ →ₐ[k] κ where
  toFun c := ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (RealHahnSeriesField.C c)).coeff 0
  map_one' := by rw [map_one, map_one, coeff_zero_one]
  map_mul' a b := by
    rw [map_mul, map_mul, coeff_zero_mul] <;> rw [isometries.norm_apply] <;> exact RealHahnSeriesField.norm_C_le_one _
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add, RealHahnSeriesField.coeff_add]
  commutes' a := by rw [← RealHahnSeriesField.algebraMap_apply, AlgEquiv.commutes, RealHahnSeriesField.algebraMap_apply, RealHahnSeriesField.coeff_C_zero]

theorem residueAlgHom_mul (g h : isometries k (RealHahnSeriesField κ)) (c : κ) : residueAlgHom (g * h) c = residueAlgHom g (residueAlgHom h c) :=
  (coeff_zero_apply_C_coeff_zero g ((isometries.norm_apply h _).trans_le (RealHahnSeriesField.norm_C_le_one c))).symm

theorem residueAlgHom_one (c : κ) : residueAlgHom (1 : isometries k (RealHahnSeriesField κ)) c = c := RealHahnSeriesField.coeff_C_zero c

noncomputable def residueAction : isometries k (RealHahnSeriesField κ) →* (κ ≃ₐ[k] κ) where
  toFun g := AlgEquiv.ofAlgHom (residueAlgHom g) (residueAlgHom g⁻¹)
    (AlgHom.ext fun c => (residueAlgHom_mul g g⁻¹ c).symm.trans (by rw [mul_inv_cancel]; exact residueAlgHom_one c))
    (AlgHom.ext fun c => (residueAlgHom_mul g⁻¹ g c).symm.trans (by rw [inv_mul_cancel]; exact residueAlgHom_one c))
  map_one' := AlgEquiv.ext (residueAlgHom_one (k := k))
  map_mul' g h := AlgEquiv.ext (residueAlgHom_mul g h)

theorem residueAction_apply (g : isometries k (RealHahnSeriesField κ)) (c : κ) :
    residueAction g c = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (RealHahnSeriesField.C c)).coeff 0 := rfl

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : SphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

instance instCompleteSpaceRealHahnSeriesField : CompleteSpace (RealHahnSeriesField κ) := completeSpace_of_sphericallyComplete (hahnField_sphericallyComplete κ)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
