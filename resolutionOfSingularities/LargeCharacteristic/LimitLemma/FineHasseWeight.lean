import LargeCharacteristic.CentreFacts
import LargeCharacteristic.LimitLemma.FineHasseEstimate

noncomputable section

namespace LargeCharacteristic

namespace FineHasseWeight

open MvPowerSeries WeightedInitialForm FineHasseEstimate
open scoped ENNReal NNReal

variable {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F]

theorem weightInf_zero (w : σ → ℝ) : weightInf w (0 : MvPowerSeries σ F) = ⊤ := by
  simp [weightInf]

theorem min_le_weightInf_add (w : σ → ℝ) (G H : MvPowerSeries σ F) :
    min (weightInf w G) (weightInf w H) ≤ weightInf w (G + H) := by
  refine le_iInf₂ fun b hb => ?_
  rw [map_add] at hb
  by_cases hG : coeff b G = 0
  · rw [hG, zero_add] at hb
    exact (min_le_right _ _).trans (iInf₂_le b hb)
  · exact (min_le_left _ _).trans (iInf₂_le b hG)

theorem weightInf_neg (w : σ → ℝ) (G : MvPowerSeries σ F) : weightInf w (-G) = weightInf w G := by
  simp [weightInf]

theorem min_le_weightInf_sub (w : σ → ℝ) (G H : MvPowerSeries σ F) :
    min (weightInf w G) (weightInf w H) ≤ weightInf w (G - H) := by
  rw [sub_eq_add_neg, ← weightInf_neg w H]
  exact min_le_weightInf_add w G (-H)

theorem weightInf_X (w : σ → ℝ) (s : σ) :
    weightInf w (X s : MvPowerSeries σ F) = ENNReal.ofReal (w s) := by
  classical
  apply le_antisymm
  · refine (iInf₂_le (Finsupp.single s 1) (by simp [coeff_X])).trans (le_of_eq ?_)
    rw [exponentWeight_single]
  · refine le_iInf₂ fun b hb => ?_
    rw [coeff_X] at hb
    have : b = Finsupp.single s 1 := by
      by_contra h
      exact hb (if_neg h)
    rw [this, exponentWeight_single]

theorem weightInf_pow {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (G : MvPowerSeries σ F) (m : ℕ) :
    weightInf w (G ^ m) = m * weightInf w G := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine le_antisymm ((iInf₂_le 0 (by simp)).trans (by simp)) (by simp)
  | succ m ih =>
    rw [pow_succ, weightInf_mul hw, ih]
    push_cast
    ring

theorem value_eq_weightInf (C : Centre σ F) {φ : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F}
    (hφ : ∀ s, φ (C.Y s) = X s) (g : MvPowerSeries σ F) :
    C.value g = weightInf C.w (φ g) := by
  rw [C.value_eq_iInf hφ]
  rfl

theorem weightInf_symm_le (w : σ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (H : PowerSeries (MvPowerSeries σ F)) (s : ℕ) :
    weightInf (weightPlus w t) ((optionEquivLeft σ F).symm H) ≤
      weightInf w (PowerSeries.coeff s H) + ENNReal.ofReal (s * t) := by
  classical
  rw [weightInf, weightInf, ENNReal.iInf_add]
  refine le_iInf fun e => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun he => ?_
  have hcoeff : coeff (e.optionElim s) ((optionEquivLeft σ F).symm H) =
      coeff e (PowerSeries.coeff s H) := by
    rw [← coeff_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply]
  refine (iInf₂_le (e.optionElim s) (by rwa [hcoeff])).trans ?_
  have hwt : exponentWeight (weightPlus w t) (e.optionElim s) =
      s * t + exponentWeight w e := by
    simp [exponentWeight, Fintype.sum_option, weightPlus]
  rw [hwt, add_comm]
  exact ENNReal.ofReal_add_le

def idealGe (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ) : Ideal (MvPowerSeries σ F) where
  carrier := {G | ENNReal.ofReal a ≤ weightInf w G}
  add_mem' {G H} hG hH := (le_min hG hH).trans (min_le_weightInf_add w G H)
  zero_mem' := by simp [weightInf_zero]
  smul_mem' c G hG := by
    show ENNReal.ofReal a ≤ weightInf w (c * G)
    rw [weightInf_mul hw]
    exact hG.trans le_add_self

theorem value_le_value_coeff (C : Centre σ F) {t : ℝ} (ht : 0 ≤ t)
    {φ : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F} (hφ : ∀ s, φ (C.Y s) = X s)
    (T : MvPowerSeries σ F →+* PowerSeries (MvPowerSeries σ F))
    (hT : ∀ j, ENNReal.ofReal (C.w j) ≤ weightInf (weightPlus C.w t)
      ((optionEquivLeft σ F).symm (PowerSeries.map φ.toRingHom (T (C.Y j)))))
    (g : MvPowerSeries σ F) (s : ℕ) :
    C.value g ≤ C.value (PowerSeries.coeff s (T g)) + ENNReal.ofReal (s * t) := by
  classical
  have hwt : ∀ o, 0 ≤ weightPlus C.w t o := fun o => by
    cases o
    · exact ht
    · exact C.nonneg _
  let Ψ : MvPowerSeries σ F →+* MvPowerSeries (Option σ) F :=
    (optionEquivLeft σ F).symm.toRingEquiv.toRingHom.comp
      ((PowerSeries.map φ.toRingHom).comp T)
  have hΨ : ∀ h, Ψ h = (optionEquivLeft σ F).symm (PowerSeries.map φ.toRingHom (T h)) :=
    fun h => rfl
  have key : ∀ a : ℝ≥0, g ∈ C.ideal a → ENNReal.ofReal a ≤ weightInf (weightPlus C.w t) (Ψ g) := by
    intro a ha
    have hle : C.ideal a ≤ Ideal.comap Ψ (idealGe (weightPlus C.w t) hwt a) := by
      rw [Centre.ideal, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      show ENNReal.ofReal a ≤ weightInf (weightPlus C.w t) (Ψ (familyMonomial C.Y b))
      simp only [familyMonomial, map_prod, map_pow]
      have hprod : ∀ u : Finset σ, ENNReal.ofReal (∑ s ∈ u, (b s : ℝ) * C.w s) ≤
          weightInf (weightPlus C.w t) (∏ s ∈ u, Ψ (C.Y s) ^ b s) := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert x u hx ih =>
          rw [Finset.sum_insert hx, Finset.prod_insert hx, weightInf_mul hwt, weightInf_pow hwt]
          refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ih)
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          exact mul_le_mul' le_rfl (by rw [hΨ]; exact hT x)
      exact (ENNReal.ofReal_le_ofReal hb).trans (hprod Finset.univ)
    exact hle ha
  have hv : C.value g ≤ weightInf (weightPlus C.w t) (Ψ g) := by
    refine iSup₂_le fun a ha => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact key a ha
  refine hv.trans ((weightInf_symm_le C.w ht _ s).trans (le_of_eq ?_))
  rw [value_eq_weightInf C hφ, RingHom.comp_apply, PowerSeries.coeff_map]
  rfl

theorem weightInf_ge_of_constantCoeff (C : Centre σ F) {t : ℝ} (ht : 0 ≤ t) (hRt : ∀ j, C.w j ≤ t)
    {φ : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F} (hφ : ∀ s, φ (C.Y s) = X s)
    (T : MvPowerSeries σ F →+* PowerSeries (MvPowerSeries σ F))
    (hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g) (j : σ) :
    ENNReal.ofReal (C.w j) ≤ weightInf (weightPlus C.w t)
      ((optionEquivLeft σ F).symm (PowerSeries.map φ.toRingHom (T (C.Y j)))) := by
  have hwt : ∀ o, 0 ≤ weightPlus C.w t o := fun o => by
    cases o
    · exact ht
    · exact C.nonneg _
  obtain ⟨Q, hQ⟩ : PowerSeries.X ∣ T (C.Y j) - PowerSeries.C (C.Y j) := by
    rw [PowerSeries.X_dvd_iff, map_sub, hT0, PowerSeries.constantCoeff_C, sub_self]
  have hsplit : T (C.Y j) = PowerSeries.C (C.Y j) + PowerSeries.X * Q := by
    rw [← hQ]
    ring
  rw [hsplit, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, map_add, map_mul]
  have h1 : (optionEquivLeft σ F).symm (PowerSeries.C (φ.toRingHom (C.Y j))) = X (some j) := by
    show (optionEquivLeft σ F).symm (PowerSeries.C (φ (C.Y j))) = _
    rw [hφ, AlgEquiv.symm_apply_eq, optionEquivLeft_X_some]
  have h2 : (optionEquivLeft σ F).symm PowerSeries.X = X none := by
    rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_none]
  rw [h1, h2]
  refine le_trans ?_ (min_le_weightInf_add _ _ _)
  refine le_min ?_ ?_
  · rw [weightInf_X]
    rfl
  · rw [weightInf_mul hwt, weightInf_X]
    exact (ENNReal.ofReal_le_ofReal (hRt j)).trans le_self_add

end FineHasseWeight

end LargeCharacteristic

end
