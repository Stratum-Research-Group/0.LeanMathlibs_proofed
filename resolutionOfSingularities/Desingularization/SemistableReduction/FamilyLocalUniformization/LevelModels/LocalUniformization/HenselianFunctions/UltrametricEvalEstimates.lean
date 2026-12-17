import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericAndBoundedSolutions
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_mul_sub_one_lt_one {a b : F} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hb)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
  rw [norm_mul]
  calc ‖a - 1‖ * ‖b - 1‖ ≤ ‖a - 1‖ * 1 := mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact ha

theorem norm_pow_sub_one_lt_one {a : F} (ha : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_mul_sub_one_lt_one ih ha

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) :
    ‖∏ i ∈ s, f i - 1‖ < 1 :=
  Finset.prod_induction f (fun x => ‖x - 1‖ < 1) (fun _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_mul_sub_one_lt_one) (by simp) h

theorem norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → F) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (by simp)) ?_)
    exact ih fun i hi => h i (by simp [hi])

theorem norm_eq_of_norm_sub_lt {a b : F} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := b) (y := a - b) h.ne'
  have e : b + (a - b) = a := by ring
  rw [e] at this; rw [this, max_eq_left h.le]

theorem norm_prod_add_pow_sub_prod_pow_lt {e : ℕ} {y δ : Fin e → F} {r : ℝ} (hr : 0 < r) (hy : ∀ i, ‖y i‖ = r)
    (hδ : ∀ i, ‖δ i‖ < r) (d : Fin e →₀ ℕ) :
    ‖∏ i, (y i + δ i) ^ d i - ∏ i, y i ^ d i‖ < ∏ i, r ^ d i := by
  have hy0 : ∀ i, y i ≠ 0 := fun i h => by
    have := hy i; rw [h, norm_zero] at this; linarith
  have e1 : ∏ i, (y i + δ i) ^ d i = (∏ i, y i ^ d i) * ∏ i, (1 + δ i / y i) ^ d i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow]; congr 1
    have := hy0 i
    field_simp
  rw [e1, ← mul_sub_one, norm_mul, norm_prod]
  have hP : ∏ i, ‖y i ^ d i‖ = ∏ i, r ^ d i := Finset.prod_congr rfl fun i _ => by rw [norm_pow, hy]
  rw [hP]
  have hpos : 0 < ∏ i, r ^ d i := Finset.prod_pos fun i _ => pow_pos hr _
  refine mul_lt_of_lt_one_right hpos ?_
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_prod_sub_one_lt_one _ _ fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_pow_sub_one_lt_one ?_ _
  rw [add_sub_cancel_left, norm_div, hy, div_lt_one hr]
  exact hδ i

variable {R : Type*} [CommRing R] (ι : R →+* F)

theorem norm_eval₂_le_of_forall_coeff_le {e : ℕ} {x : Fin e → F} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, ‖x i‖ ≤ r)
    (P : MvPolynomial (Fin e) R) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ d, ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ M) :
    ‖eval₂ ι x P‖ ≤ M := by
  rw [eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM0 fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hM d)
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

theorem norm_eval₂_add_eq_of_norm_lt_radius {e : ℕ} {y δ : Fin e → F} {r : ℝ} (hr : 0 < r) (hy : ∀ i, ‖y i‖ = r)
    (hδ : ∀ i, ‖δ i‖ < r) (P : MvPolynomial (Fin e) R)
    (hG : ∀ d, ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι y P‖) :
    ‖eval₂ ι (y + δ) P‖ = ‖eval₂ ι y P‖ := by
  classical
  have hx : ∀ i, ‖(y + δ) i‖ ≤ r := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy i).le (hδ i).le)
  by_cases h0 : eval₂ ι y P = 0
  · rw [h0, norm_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_eval₂_le_of_forall_coeff_le ι hr.le hx P le_rfl fun d => ?_
    have := hG d; rwa [h0, norm_zero] at this
  have hM : 0 < ‖eval₂ ι y P‖ := norm_pos_iff.2 h0
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_eq_of_norm_sub_lt ?_
  have e1 : eval₂ ι (y + δ) P - eval₂ ι y P =
      ∑ d ∈ P.support, ι (P.coeff d) * (∏ i, (y i + δ i) ^ d i - ∏ i, y i ^ d i) := by
    rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Pi.add_apply]; ring
  rw [e1]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_sum_lt_of_forall_norm_lt _ _ hM fun d _ => ?_
  rw [norm_mul]
  by_cases hc : ι (P.coeff d) = 0
  · rw [hc, norm_zero, zero_mul]; exact hM
  have hc' : 0 < ‖ι (P.coeff d)‖ := norm_pos_iff.2 hc
  calc ‖ι (P.coeff d)‖ * ‖∏ i, (y i + δ i) ^ d i - ∏ i, y i ^ d i‖
      < ‖ι (P.coeff d)‖ * ∏ i, r ^ d i := mul_lt_mul_of_pos_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_prod_add_pow_sub_prod_pow_lt hr hy hδ d) hc'
    _ ≤ _ := hG d

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound
