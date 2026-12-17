import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RealHahnSeriesField

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

class CoeffsInBaseField (k₀ : outParam Type*) (k κ : Type*) [Field k₀] [Field k] [Field κ] [Algebra k₀ κ] [Algebra k₀ k]
    [Algebra k (RealHahnSeriesField κ)] : Prop where
  const : ∀ c : k₀, algebraMap k (RealHahnSeriesField κ) (algebraMap k₀ k c) = RealHahnSeriesField.C (algebraMap k₀ κ c)
  coef : ∀ (c : k) (γ : ℝ), (algebraMap k (RealHahnSeriesField κ) c).coeff γ ∈ range (algebraMap k₀ κ)

theorem CoeffsInBaseField.coeffsInBaseField_self (k κ : Type*) [Field k] [Field κ] [Algebra k κ] : CoeffsInBaseField k k κ where
  const c := RealHahnSeriesField.algebraMap_apply c
  coef c γ := by
    rw [RealHahnSeriesField.algebraMap_apply]
    by_cases h : γ = 0
    · subst h
      exact ⟨c, (RealHahnSeriesField.coeff_C_zero _).symm⟩
    · exact ⟨0, by rw [map_zero, RealHahnSeriesField.coeff_C_of_ne h]⟩

instance CoeffsInBaseField.instSelf (k κ : Type*) [Field k] [Field κ] [Algebra k κ] : CoeffsInBaseField k k κ := CoeffsInBaseField.coeffsInBaseField_self k κ

namespace CoeffsInBaseField

variable {k₀ k κ : Type*} [Field k₀] [Field k] [Field κ] [Algebra k₀ κ] [Algebra k₀ k]
  [Algebra k (RealHahnSeriesField κ)] (hT : CoeffsInBaseField k₀ k κ)
include hT

theorem algebraMap_algebraMap_eq_C_algebraMap (c : k₀) : algebraMap k (RealHahnSeriesField κ) (algebraMap k₀ k c) = RealHahnSeriesField.C (algebraMap k₀ κ c) :=
  hT.const c

theorem norm_algebraMap_algebraMap_le_one (c : k₀) : ‖algebraMap k (RealHahnSeriesField κ) (algebraMap k₀ k c)‖ ≤ 1 := by
  rw [hT.const]
  exact RealHahnSeriesField.norm_C_le_one _

variable {κ₀ : Type*} [Field κ₀] [Algebra k₀ κ₀] [Algebra κ₀ κ] [IsScalarTower k₀ κ₀ κ]

noncomputable def coeffActionEquiv (σ : κ ≃ₐ[κ₀] κ) : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ where
  toFun := RealHahnSeriesField.map (σ : κ →+* κ)
  invFun := RealHahnSeriesField.map (σ.symm : κ →+* κ)
  left_inv x := RealHahnSeriesField.ext fun γ => σ.symm_apply_apply _
  right_inv x := RealHahnSeriesField.ext fun γ => σ.apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' a := RealHahnSeriesField.ext fun γ => by
    obtain ⟨b, hb⟩ := hT.coef a γ
    change σ ((algebraMap k (RealHahnSeriesField κ) a).coeff γ) = (algebraMap k (RealHahnSeriesField κ) a).coeff γ
    rw [← hb, IsScalarTower.algebraMap_apply k₀ κ₀ κ]
    exact σ.commutes _

noncomputable def coeffAction : (κ ≃ₐ[κ₀] κ) →* isometries k (RealHahnSeriesField κ) where
  toFun σ := ⟨hT.coeffActionEquiv σ, fun x => RealHahnSeriesField.norm_map _ x⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ => RealHahnSeriesField.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ => RealHahnSeriesField.ext fun _ => rfl)

@[simp] theorem coeff_coeffAction_apply (σ : κ ≃ₐ[κ₀] κ) (x : RealHahnSeriesField κ) (γ : ℝ) :
    ((hT.coeffAction σ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x).coeff γ = σ (x.coeff γ) := rfl

theorem coeffAction_apply_eq_self_of_coeff_invariant (σ : κ ≃ₐ[κ₀] κ) {x : RealHahnSeriesField κ} (hx : ∀ γ, σ (x.coeff γ) = x.coeff γ) :
    (hT.coeffAction σ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x = x := RealHahnSeriesField.ext hx

theorem coeffAction_comp_eq_self {K : Type*} [Field K] [Algebra k K] (P : K →ₐ[k] RealHahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    ((hT.coeffAction σ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp P = P :=
  AlgHom.ext fun f => hT.coeffAction_apply_eq_self_of_coeff_invariant σ fun γ => by
    obtain ⟨a, ha⟩ := hP f γ
    change σ ((P f).coeff γ) = (P f).coeff γ
    rw [← ha, σ.commutes]

noncomputable def coeffActionRestrict {K : Type*} [Field K] [Algebra k K] (P : K →ₐ[k] RealHahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) : (κ ≃ₐ[κ₀] κ) →* gradedStabilizer P :=
  (hT.coeffAction).codRestrict (gradedStabilizer P) fun σ => by
    rw [mem_gradedStabilizer, hT.coeffAction_comp_eq_self P hP]
    exact HasSameLeadingTerms.refl P

@[simp] theorem coe_coeffActionRestrict {K : Type*} [Field K] [Algebra k K] (P : K →ₐ[k] RealHahnSeriesField κ)
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) (σ : κ ≃ₐ[κ₀] κ) :
    (hT.coeffActionRestrict P hP σ : isometries k (RealHahnSeriesField κ)) = hT.coeffAction σ := rfl

end CoeffsInBaseField

theorem CoeffsInBaseField.coeffAction_self_eq (k : Type*) {κ κ₀ : Type*} [Field k] [Field κ] [Field κ₀] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] (σ : κ ≃ₐ[κ₀] κ) :
    (CoeffsInBaseField.coeffsInBaseField_self k κ).coeffAction σ = RealHahnSeriesField.coeffAction k σ := rfl

class SupportInValueGroup (k κ : Type*) [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] : Prop where
  supp : ∀ (c : k) (γ : ℝ), (algebraMap k (RealHahnSeriesField κ) c).coeff γ ≠ 0 →
    ∃ d : k, d ≠ 0 ∧ (algebraMap k (RealHahnSeriesField κ) d).order = γ

instance SupportInValueGroup.instConst (k κ : Type*) [Field k] [Field κ] [Algebra k κ] : SupportInValueGroup k κ where
  supp c γ h := by
    rw [RealHahnSeriesField.algebraMap_apply] at h
    by_cases hγ : γ = 0
    · subst hγ
      refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one]
      change HahnSeries.order (1 : HahnSeries ℝ κ) = 0
      exact HahnSeries.order_one
    · exact absurd (RealHahnSeriesField.coeff_C_of_ne hγ _) h

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
