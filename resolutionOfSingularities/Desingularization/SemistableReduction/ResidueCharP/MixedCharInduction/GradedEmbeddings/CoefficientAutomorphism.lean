import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
open Set
universe u

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding CoeffsInBaseField SupportInValueGroup
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

class CompatibleResidueGround (k₀ : outParam Type*) (k : Type*) (κ : Type u) [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ]
    [Algebra k (OfResidueField κ)] : Prop where
  reslift : ∀ a : k₀, ∃ c : k, ‖algebraMap k (OfResidueField κ) c‖ ≤ 1 ∧ (algebraMap k (OfResidueField κ) c).coeff 0 = algebraMap k₀ κ a
  coef : ∀ (c : k) (γ : ℝ), (algebraMap k (OfResidueField κ) c).coeff γ ∈ range (algebraMap k₀ κ)

namespace CompatibleResidueGround

variable {k₀ k : Type*} {κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ]
  [Algebra k (OfResidueField κ)] (hT : CompatibleResidueGround k₀ k κ)
include hT

noncomputable def residueLift (a : k₀) : k := (hT.reslift a).choose

theorem norm_algebraMap_residueLift_le_one (a : k₀) : ‖algebraMap k (OfResidueField κ) (hT.residueLift a)‖ ≤ 1 := (hT.reslift a).choose_spec.1

theorem coeff_zero_algebraMap_groundLift (a : k₀) : (algebraMap k (OfResidueField κ) (hT.residueLift a)).coeff 0 = algebraMap k₀ κ a :=
  (hT.reslift a).choose_spec.2

theorem norm_algebraMap_residueLift_sub_teichmullerHom_lt_one (a : k₀) : ‖algebraMap k (OfResidueField κ) (hT.residueLift a) - TeichmullerSeries.teichmullerHom (algebraMap k₀ κ a)‖ < 1 := by
  rw [← hT.coeff_zero_algebraMap_groundLift a]
  exact TeichmullerSeries.norm_sub_teichmullerHom_coeff_zero_lt_one (hT.norm_algebraMap_residueLift_le_one a)

variable {κ₀ : Type*} [Field κ₀] [Algebra k₀ κ₀] [Algebra κ₀ κ] [IsScalarTower k₀ κ₀ κ]

noncomputable def coeffAlgEquiv (σ : κ ≃ₐ[κ₀] κ) : OfResidueField κ ≃ₐ[k] OfResidueField κ where
  toFun := TeichmullerSeries.mapOfResidueField (σ : κ →+* κ)
  invFun := TeichmullerSeries.mapOfResidueField (σ.symm : κ →+* κ)
  left_inv _ := TeichmullerSeries.ext fun _ => σ.symm_apply_apply _
  right_inv _ := TeichmullerSeries.ext fun _ => σ.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' a := TeichmullerSeries.ext fun γ => by
    obtain ⟨b, hb⟩ := hT.coef a γ
    change σ ((algebraMap k (OfResidueField κ) a).coeff γ) = (algebraMap k (OfResidueField κ) a).coeff γ
    rw [← hb, IsScalarTower.algebraMap_apply k₀ κ₀ κ]
    exact σ.commutes _

noncomputable def coeffAut : (κ ≃ₐ[κ₀] κ) →* isometries k (OfResidueField κ) where
  toFun σ := ⟨hT.coeffAlgEquiv σ, fun x => TeichmullerSeries.norm_mapOfResidueField _ x⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ => TeichmullerSeries.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ => TeichmullerSeries.ext fun _ => rfl)

@[simp] theorem coeffAut_coeff (σ : κ ≃ₐ[κ₀] κ) (x : OfResidueField κ) (γ : ℝ) :
    ((hT.coeffAut σ : OfResidueField κ ≃ₐ[k] OfResidueField κ) x).coeff γ = σ (x.coeff γ) := rfl

theorem coeffAut_apply_eq_of_coeff_invariant (σ : κ ≃ₐ[κ₀] κ) {x : OfResidueField κ} (hx : ∀ γ, σ (x.coeff γ) = x.coeff γ) :
    (hT.coeffAut σ : OfResidueField κ ≃ₐ[k] OfResidueField κ) x = x := TeichmullerSeries.ext hx

theorem coeffAut_comp_eq_of_coeff_mem_range {K : Type*} [Field K] [Algebra k K] (P : K →ₐ[k] OfResidueField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    ((hT.coeffAut σ : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp P = P :=
  AlgHom.ext fun f => hT.coeffAut_apply_eq_of_coeff_invariant σ fun γ => by
    obtain ⟨a, ha⟩ := hP f γ
    change σ ((P f).coeff γ) = (P f).coeff γ
    rw [← ha, σ.commutes]

noncomputable def coeffAutOfPoint {K : Type*} [Field K] [Algebra k K] (P : K →ₐ[k] OfResidueField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) : (κ ≃ₐ[κ₀] κ) →* gradedStabilizer P :=
  (hT.coeffAut).codRestrict (gradedStabilizer P) fun σ => by
    rw [mem_gradedStabilizer, hT.coeffAut_comp_eq_of_coeff_mem_range P hP]
    exact HasSameLeadingTerms.refl P

@[simp] theorem coe_isometryOfPoint {K : Type*} [Field K] [Algebra k K] (P : K →ₐ[k] OfResidueField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    (hT.coeffAutOfPoint P hP σ : isometries k (OfResidueField κ)) = hT.coeffAut σ := rfl

end CompatibleResidueGround

class ExponentsInValueGroup (k : Type*) (κ : Type u) [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] : Prop where
  supp : ∀ (c : k) (γ : ℝ), (algebraMap k (OfResidueField κ) c).coeff γ ≠ 0 →
    ∃ d : k, d ≠ 0 ∧ (algebraMap k (OfResidueField κ) d).order = γ

theorem exists_ne_zero_order_algebraMap_eq_e (k : Type*) (κ : Type u) [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] :
    ∃ d : k, d ≠ 0 ∧ (algebraMap k (OfResidueField κ) d).order = TeichmullerSeries.Parameters.e κ := by
  have hp : ((TeichmullerSeries.Parameters.p κ : ℕ) : OfResidueField κ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : (TeichmullerSeries.Parameters.p κ).Prime).ne_zero
  refine ⟨((TeichmullerSeries.Parameters.p κ : ℕ) : k), fun h => hp ?_, ?_⟩
  · rw [← map_natCast (algebraMap k (OfResidueField κ)), h, map_zero]
  · rw [map_natCast]
    have h1 := TeichmullerSeries.norm_eq_exp_neg_order hp
    rw [TeichmullerSeries.norm_natCast_p_eq_exp_neg_e, Real.exp_eq_exp] at h1
    linarith

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
