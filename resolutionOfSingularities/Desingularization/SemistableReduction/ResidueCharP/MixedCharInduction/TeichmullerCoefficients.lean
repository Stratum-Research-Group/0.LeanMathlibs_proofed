import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PAdicHahnSeriesFieldSummary
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PAdicHahnSeriesField
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.CoefficientRingEquiv
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAutomorphisms
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {κ κ' : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
  [Field κ'] [CharP κ' p] [PerfectRing κ' p] [NormedFieldModel p e κ']

noncomputable def mapOfPos (he : 0 < e) (f : κ →+* κ') : TeichmullerSeries p e κ →+* TeichmullerSeries p e κ' := mapRingHom pAdicHahnSeriesFieldProperties.mapIsRingHom he f

@[simp] theorem coeff_mapOfPos (he : 0 < e) (f : κ →+* κ') (x : TeichmullerSeries p e κ) (γ : ℝ) :
    (mapOfPos he f x).coeff γ = f (x.coeff γ) := rfl

@[simp] theorem norm_mapOfPos (he : 0 < e) (f : κ →+* κ') (x : TeichmullerSeries p e κ) : ‖mapOfPos he f x‖ = ‖x‖ :=
  (pAdicHahnSeriesFieldProperties.normMap p e he κ κ' f).1 x

end

section
variable {κ : Type u} [Field κ] [Parameters κ]

@[simp] theorem coeff_zero (γ : ℝ) : (0 : OfResidueField κ).coeff γ = 0 := pAdicHahnSeriesFieldProperties.teichmullerNormCoeffZero _ _ Parameters.e_pos κ γ

theorem order_one : (1 : OfResidueField κ).order = 0 := pAdicHahnSeriesFieldProperties.s_ord_one _ _ Parameters.e_pos κ

theorem coeff_order_ne_zero {x : OfResidueField κ} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  pAdicHahnSeriesFieldProperties.s_coeff_ord_ne_zero _ _ Parameters.e_pos κ x hx

theorem order_mul {x y : OfResidueField κ} (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order :=
  pAdicHahnSeriesFieldProperties.s_ord_mul _ _ Parameters.e_pos κ x y hx hy

theorem leadingCoeff_mul (x y : OfResidueField κ) : (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff := pAdicHahnSeriesFieldProperties.s_lc_mul _ _ Parameters.e_pos κ x y

theorem norm_eq_exp_neg_order {x : OfResidueField κ} (hx : x ≠ 0) : ‖x‖ = Real.exp (-x.order) :=
  pAdicHahnSeriesFieldProperties.s_norm_of_ne _ _ Parameters.e_pos κ x hx

theorem norm_le_exp_neg_iff {x : OfResidueField κ} {γ : ℝ} : ‖x‖ ≤ Real.exp (-γ) ↔ ∀ δ < γ, x.coeff δ = 0 :=
  pAdicHahnSeriesFieldProperties.s_norm_le_exp_iff _ _ Parameters.e_pos κ x γ

theorem exp_neg_le_norm_of_coeff_ne_zero {x : OfResidueField κ} {γ : ℝ} (h : x.coeff γ ≠ 0) : Real.exp (-γ) ≤ ‖x‖ :=
  pAdicHahnSeriesFieldProperties.s_exp_le_norm_of_coeff_ne_zero _ _ Parameters.e_pos κ x γ h

theorem norm_le_one_iff {x : OfResidueField κ} : ‖x‖ ≤ 1 ↔ ∀ δ < 0, x.coeff δ = 0 :=
  pAdicHahnSeriesFieldProperties.s_norm_le_one_iff _ _ Parameters.e_pos κ x

theorem norm_lt_one_iff {x : OfResidueField κ} : ‖x‖ < 1 ↔ ∀ δ ≤ 0, x.coeff δ = 0 :=
  pAdicHahnSeriesFieldProperties.s_norm_lt_one_iff _ _ Parameters.e_pos κ x

theorem norm_le_of_support_subset {κ' : Type u} [Field κ'] [Parameters κ'] {x : OfResidueField κ} {y : OfResidueField κ'}
    (h : ∀ γ, y.coeff γ = 0 → x.coeff γ = 0) : ‖x‖ ≤ ‖y‖ := by
  by_cases hy : y = 0
  · have hx : x = 0 := TeichmullerSeries.ext fun γ => by rw [h γ (by rw [hy, coeff_zero]), coeff_zero]
    rw [hx, hy, norm_zero, norm_zero]
  · rw [norm_eq_exp_neg_order hy, norm_le_exp_neg_iff]
    exact fun δ hδ => h δ (coeff_eq_zero_of_lt_order hδ)

noncomputable def singleOfResidueField (γ : ℝ) (a : κ) : OfResidueField κ := single γ a

@[simp] theorem coeff_singleOfResidueField_same (γ : ℝ) (a : κ) : (singleOfResidueField γ a : OfResidueField κ).coeff γ = a :=
  coeff_single_same γ a

theorem coeff_singleOfResidueField_of_ne {γ δ : ℝ} (h : δ ≠ γ) (a : κ) : (singleOfResidueField γ a : OfResidueField κ).coeff δ = 0 :=
  coeff_single_of_ne h a

def mkOfResidueField (f : ℝ → κ) (hf : (Function.support f).IsWF) : OfResidueField κ := mk f hf

@[simp] theorem coeff_mkOfResidueField (f : ℝ → κ) (hf : (Function.support f).IsWF) (γ : ℝ) :
    (mkOfResidueField f hf : OfResidueField κ).coeff γ = f γ := rfl

theorem norm_natCast_p_eq_exp_neg_e : ‖((Parameters.p κ : ℕ) : OfResidueField κ)‖ = Real.exp (-Parameters.e κ) := pAdicHahnSeriesFieldProperties.s_norm_p _ _ Parameters.e_pos κ

theorem norm_natCast_p_lt_one : ‖((Parameters.p κ : ℕ) : OfResidueField κ)‖ < 1 := by
  rw [norm_natCast_p_eq_exp_neg_e, Real.exp_lt_one_iff]
  exact neg_lt_zero.2 Parameters.e_pos

instance instCharZeroOfResidueField : CharZero (OfResidueField κ) := pAdicHahnSeriesFieldProperties.s_char_zero _ _ Parameters.e_pos κ

instance instCompleteSpaceOfResidueField : CompleteSpace (OfResidueField κ) := pAdicHahnSeriesFieldProperties.completeSpaceOfField _ _ Parameters.e_pos κ

noncomputable def teichmullerHom : κ →*₀ OfResidueField κ where
  toFun := teichmuller
  map_zero' := (pAdicHahnSeriesFieldProperties.s_C_mul _ _ Parameters.e_pos κ).2.2
  map_one' := (pAdicHahnSeriesFieldProperties.s_C_mul _ _ Parameters.e_pos κ).2.1
  map_mul' := (pAdicHahnSeriesFieldProperties.s_C_mul _ _ Parameters.e_pos κ).1

theorem teichmullerHom_apply (a : κ) : (teichmullerHom a : OfResidueField κ) = single 0 a := rfl

@[simp] theorem coeff_teichmullerHom_zero (a : κ) : (teichmullerHom a).coeff 0 = a := coeff_teichmuller_zero a

theorem coeff_teichmullerHom_of_ne_zero {δ : ℝ} (h : δ ≠ 0) (a : κ) : (teichmullerHom a).coeff δ = 0 := coeff_teichmuller_of_ne h a

theorem norm_teichmullerHom {a : κ} (ha : a ≠ 0) : ‖teichmullerHom a‖ = 1 := pAdicHahnSeriesFieldProperties.s_norm_C _ _ Parameters.e_pos κ a ha

theorem norm_teichmullerHom_le_one (a : κ) : ‖teichmullerHom a‖ ≤ 1 := pAdicHahnSeriesFieldProperties.s_norm_C_le _ _ Parameters.e_pos κ a

theorem exp_neg_e_lt_one : Real.exp (-Parameters.e κ) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact neg_lt_zero.2 Parameters.e_pos

theorem norm_teichmullerHom_add_sub_lt_one (a b : κ) : ‖teichmullerHom a + teichmullerHom b - teichmullerHom (a + b)‖ < 1 :=
  lt_of_le_of_lt (pAdicHahnSeriesFieldProperties.s_C_add_norm _ _ Parameters.e_pos κ a b).1 exp_neg_e_lt_one

theorem norm_sub_teichmullerHom_coeff_zero_lt_one {x : OfResidueField κ} (hx : ‖x‖ ≤ 1) : ‖x - teichmullerHom (x.coeff 0)‖ < 1 :=
  pAdicHahnSeriesFieldProperties.s_norm_sub_C_coeff_zero _ _ Parameters.e_pos κ x hx

theorem coeff_add_of_forall_lt_coeff_right_eq_zero (x : OfResidueField κ) {y : OfResidueField κ} {γ : ℝ} (hy : ∀ δ < γ, y.coeff δ = 0) :
    (∀ δ < γ, (x + y).coeff δ = x.coeff δ) ∧ (x + y).coeff γ = x.coeff γ + y.coeff γ :=
  pAdicHahnSeriesFieldProperties.addLevelp _ _ Parameters.e_pos κ x y γ hy

theorem norm_sub_le_exp_neg_iff {x y : OfResidueField κ} {γ : ℝ} :
    ‖x - y‖ ≤ Real.exp (-γ) ↔ ∀ δ < γ, x.coeff δ = y.coeff δ :=
  (pAdicHahnSeriesFieldProperties.truncNorm _ _ Parameters.e_pos κ x y γ).2.1

theorem norm_sub_lt_exp_neg_iff {x y : OfResidueField κ} {γ : ℝ} :
    ‖x - y‖ < Real.exp (-γ) ↔ ∀ δ ≤ γ, x.coeff δ = y.coeff δ :=
  (pAdicHahnSeriesFieldProperties.truncNorm _ _ Parameters.e_pos κ x y γ).2.2

theorem norm_sub_lt_one_iff {x y : OfResidueField κ} : ‖x - y‖ < 1 ↔ ∀ δ ≤ 0, x.coeff δ = y.coeff δ := by
  simpa using norm_sub_lt_exp_neg_iff (x := x) (y := y) (γ := 0)

theorem coeff_zero_add_of_norm_le_one {x y : OfResidueField κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 :=
  ((pAdicHahnSeriesFieldProperties.resid _ _ Parameters.e_pos κ).1 x y hx hy).1

@[simp] theorem coeff_zero_one : (1 : OfResidueField κ).coeff 0 = 1 := (pAdicHahnSeriesFieldProperties.resid _ _ Parameters.e_pos κ).2.2.1

theorem coeff_zero_neg_of_norm_le_one {x : OfResidueField κ} (hx : ‖x‖ ≤ 1) : (-x).coeff 0 = -x.coeff 0 := by
  have h := coeff_zero_add_of_norm_le_one hx (show ‖-x‖ ≤ 1 by rwa [norm_neg])
  rw [add_neg_cancel, coeff_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

noncomputable abbrev ballOfResidueField (κ : Type u) [Field κ] [Parameters κ] : Subring (OfResidueField κ) := unitBall (Parameters.p κ) (Parameters.e κ) κ

noncomputable def residueMapOfResidueField : ballOfResidueField κ →+* κ := residueRingHom pAdicHahnSeriesFieldProperties.resid Parameters.e_pos

@[simp] theorem residueMapOfResidueField_apply (x : ballOfResidueField κ) : residueMapOfResidueField x = (x : OfResidueField κ).coeff 0 := rfl

noncomputable def mapOfResidueField (f : κ →+* κ) : OfResidueField κ →+* OfResidueField κ := mapOfPos Parameters.e_pos f

@[simp] theorem coeff_mapOfResidueField (f : κ →+* κ) (x : OfResidueField κ) (γ : ℝ) : (mapOfResidueField f x).coeff γ = f (x.coeff γ) := rfl

@[simp] theorem norm_mapOfResidueField (f : κ →+* κ) (x : OfResidueField κ) : ‖mapOfResidueField f x‖ = ‖x‖ := norm_mapOfPos _ f x

noncomputable def mapRingEquiv (σ : κ ≃+* κ) : OfResidueField κ ≃+* OfResidueField κ where
  toFun := mapOfResidueField (σ : κ →+* κ)
  invFun := mapOfResidueField (σ.symm : κ →+* κ)
  left_inv _ := TeichmullerSeries.ext fun _ => σ.symm_apply_apply _
  right_inv _ := TeichmullerSeries.ext fun _ => σ.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem coeff_mapRingEquiv (σ : κ ≃+* κ) (x : OfResidueField κ) (γ : ℝ) : (mapRingEquiv σ x).coeff γ = σ (x.coeff γ) := rfl

@[simp] theorem norm_mapRingEquiv (σ : κ ≃+* κ) (x : OfResidueField κ) : ‖mapRingEquiv σ x‖ = ‖x‖ := norm_mapOfResidueField _ x

noncomputable def twistRingHom (χ : Multiplicative ℝ →* κˣ) (h : χ (Multiplicative.ofAdd (Parameters.e κ)) = 1) :
    OfResidueField κ →+* OfResidueField κ where
  toFun := twist (fun g => (χ (Multiplicative.ofAdd g) : κ))
  map_one' := (pAdicHahnSeriesFieldProperties.frobenius_twist _ _ Parameters.e_pos κ χ h).2.2
  map_mul' := (pAdicHahnSeriesFieldProperties.frobenius_twist _ _ Parameters.e_pos κ χ h).2.1
  map_zero' := TeichmullerSeries.ext fun γ => by rw [coeff_twist, coeff_zero, zero_mul]
  map_add' := (pAdicHahnSeriesFieldProperties.frobenius_twist _ _ Parameters.e_pos κ χ h).1

@[simp] theorem coeff_twistRingHom (χ : Multiplicative ℝ →* κˣ) (h : χ (Multiplicative.ofAdd (Parameters.e κ)) = 1)
    (x : OfResidueField κ) (γ : ℝ) :
    (twistRingHom χ h x).coeff γ = x.coeff γ * χ (Multiplicative.ofAdd γ) := rfl

end
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

def OfResidueFieldSphericallyComplete : Prop := ∀ (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ], SphericallyComplete (OfResidueField κ)

def OfResidueFieldIsAlgClosed : Prop := ∀ (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ] [IsAlgClosed κ], IsAlgClosed (OfResidueField κ)

theorem ofResidueFieldSphericallyComplete : OfResidueFieldSphericallyComplete.{u} := fun κ _ _ => TeichmullerSeries.pAdicHahnSeriesFieldProperties.f2 _ _ TeichmullerSeries.Parameters.e_pos κ

theorem ofResidueFieldIsAlgClosed : OfResidueFieldIsAlgClosed.{u} := fun κ _ _ _ => TeichmullerSeries.pAdicHahnSeriesFieldProperties.f3 _ _ TeichmullerSeries.Parameters.e_pos κ

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
