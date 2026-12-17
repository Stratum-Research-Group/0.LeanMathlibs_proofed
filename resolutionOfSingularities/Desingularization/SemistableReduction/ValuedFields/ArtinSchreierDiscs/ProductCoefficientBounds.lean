import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ProperFlowConditions
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

section
open Polynomial
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist Q]

lemma norm_sub_le_max {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have h := IsUltrametricDist.norm_add_le_max a (-b)
  rw [norm_neg, ← sub_eq_add_neg] at h
  exact h

def bound (H : P[X]) (B : ℝ) : Prop := ∀ i, ‖H.coeff i‖ ≤ B

lemma hasBoundedCoeffs_X_sub_mul [IsUltrametricDist P] {H : P[X]} {B : ℝ} (hB : 0 ≤ B) (hH : bound H B) (z : P) :
    bound ((X - C z) * H) (max 1 ‖z‖ * B) := by
  intro i
  rw [sub_mul, coeff_sub, coeff_C_mul]
  have hXH : ‖(X * H).coeff i‖ ≤ B := by
    cases i with
    | zero => simp [hB]
    | succ i =>
      rw [coeff_X_mul]
      exact hH i
  have hzH : ‖z * H.coeff i‖ ≤ ‖z‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hH i) (norm_nonneg _)
  apply (norm_sub_le_max _ _).trans
  apply max_le
  · exact hXH.trans (le_mul_of_one_le_left hB (le_max_left _ _))
  · exact hzH.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

lemma hasBoundedCoeffs_prod [IsUltrametricDist P] (s : Multiset P) :
    bound (s.map fun z => X - C z).prod (s.map fun z => max 1 ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hnn : 0 ≤ (s.map fun z => max 1 ‖z‖).prod := by
      apply Multiset.prod_nonneg
      intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
      positivity
    exact hasBoundedCoeffs_X_sub_mul hnn ih z

variable (ι : P →+* Q)

lemma norm_eval₂_prod (t : Q) (s : Multiset P) :
    ‖(s.map fun z => X - C z).prod.eval₂ ι t‖ = (s.map fun z => ‖t - ι z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [eval₂_mul, ih]

theorem norm_coeff_le_norm_eval₂ [IsUltrametricDist P] [IsAlgClosed P] {t : Q} {s : ℝ} (hs : 0 < s)
    (G : P[X]) (hG : ∀ z ∈ G.roots, s * max 1 ‖z‖ ≤ ‖t - ι z‖) (hι : ∀ x, ‖ι x‖ = ‖x‖) (i : ℕ) :
    ‖G.coeff i‖ * s ^ G.natDegree ≤ ‖G.eval₂ ι t‖ := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := G))
  have hcard : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  set s0 := G.roots
  have hb := hasBoundedCoeffs_prod s0 i
  have hv : ‖G.eval₂ ι t‖ = ‖G.leadingCoeff‖ * (s0.map fun z => ‖t - ι z‖).prod := by
    conv_lhs => rw [← hfac]
    rw [eval₂_mul, eval₂_C, norm_mul, hι, norm_eval₂_prod]
  have hc : G.coeff i = G.leadingCoeff * (s0.map fun z => X - C z).prod.coeff i := by
    conv_lhs => rw [← hfac]
    rw [coeff_C_mul]
  have hprod : s ^ G.natDegree * (s0.map fun z => max 1 ‖z‖).prod ≤
      (s0.map fun z => ‖t - ι z‖).prod := by
    rw [← hcard, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    apply Multiset.prod_map_le_prod_map₀
    · intro z _
      positivity
    · intro z hz
      exact hG z hz
  rw [hc, hv, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ‖(s0.map fun z => X - C z).prod.coeff i‖ * s ^ G.natDegree
      ≤ (s0.map fun z => max 1 ‖z‖).prod * s ^ G.natDegree :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg hs.le _)
    _ ≤ _ := by
        rw [mul_comm]
        exact hprod

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation
