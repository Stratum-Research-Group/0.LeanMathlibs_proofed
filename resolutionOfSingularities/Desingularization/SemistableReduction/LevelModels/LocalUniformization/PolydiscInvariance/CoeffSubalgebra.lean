import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionRankAndTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

def coeffSubalgebra (S : Subalgebra vk.integer K) (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (S : Set K) F}
  mul_mem' := fun hF hG => hasCoeffsIn_mul hF hG
  add_mem' := fun {F G} hF hG d => by rw [map_add]; exact add_mem (hF d) (hG d)
  algebraMap_mem' := fun c => by
    rw [MvPowerSeries.algebraMap_apply]
    exact hasCoeffsIn_C (Subalgebra.algebraMap_mem S c)

theorem polynomialSubalgebra_le_coeffSubalgebra (S : Subalgebra vk.integer K) : polynomialSubalgebra S σ ≤ coeffSubalgebra S σ := by
  classical
  refine Algebra.adjoin_le ?_
  rintro F (⟨c, hc, rfl⟩ | ⟨j, rfl⟩)
  · exact hasCoeffsIn_C hc
  · intro d
    rw [coeff_X]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem

section
variable {η : SeminormPoint vk K}

theorem apply_sum_le (hR : η.R = ⊤) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, η.v (f i) ≤ t) : η.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, toFun_zero hR]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (η.add _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem apply_coeff_mul_le_mul (hR : η.R = ⊤) {F G : MvPowerSeries σ K} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF : ∀ d, η.v (coeff d F) ≤ s) (hG : ∀ d, η.v (coeff d G) ≤ t) : ∀ d, η.v (coeff d (F * G)) ≤ s * t := by
  classical
  intro d
  rw [coeff_mul]
  refine apply_sum_le hR _ _ (mul_nonneg hs ht) fun i _ => ?_
  rw [η.mul _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)]
  exact mul_le_mul (hF _) (hG _) (η.nonneg _) hs

theorem apply_coeff_sub_le (hR : η.R = ⊤) {F G : MvPowerSeries σ K} {t : ℝ}
    (hF : ∀ d, η.v (coeff d F) ≤ t) (hG : ∀ d, η.v (coeff d G) ≤ t) : ∀ d, η.v (coeff d (F - G)) ≤ t := by
  intro d
  rw [map_sub, sub_eq_add_neg]
  have hn : η.v (-coeff d G) = η.v (coeff d G) := by
    have h1 : η.v (-1) = 1 := by
      have := η.mul (-1) (mem_support_of_eq_top hR _) (-1) (mem_support_of_eq_top hR _)
      rw [neg_one_mul, neg_neg, η.one] at this
      nlinarith [η.nonneg (-1 : K)]
    rw [neg_eq_neg_one_mul, η.mul _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _), h1, one_mul]
  exact (η.add _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)).trans (max_le (hF d) (hn ▸ hG d))

theorem apply_coeff_le_one_of_hasCoeffsIn {R : Subalgebra vk.integer K} (hc : η.HasCenter R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) :
    ∀ d, η.v (coeff d F) ≤ 1 := fun d => (hc.2 _ (hF d)).1

theorem apply_pos_of_ne_zero (hR : η.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < η.v x :=
  lt_of_le_of_ne (η.nonneg x) fun h => hx (eq_zero_of_toFun_eq_zero hR h.symm)

theorem gaussNorm_pos (hR : η.R = ⊤) {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, η.v (coeff d F) ≤ t) (hF : F ≠ 0) :
    0 < gaussNorm η F := by
  obtain ⟨d, hd⟩ : ∃ d, coeff d F ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (MvPowerSeries.ext fun d => by rw [h d, map_zero])
  exact (apply_pos_of_ne_zero hR hd).trans_le (apply_coeff_le_gaussNorm hb d)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
