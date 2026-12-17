import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesMatrix
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

variable (U) in
noncomputable def stalkAlgebra : stalk U.K' →+* U.AA :=
  (stalkInclusion U.K').codRestrict U.AA fun a => extensionField_le_ambient (a : U.K').2

variable (U) in
noncomputable def algebraEvaluation : MvPolynomial (Fin U.M) (stalk U.K') →+* U.AA := eval₂Hom (stalkAlgebra U) (algebraVariable U)

lemma evaluation_coe (G : MvPolynomial (Fin U.M) (stalk U.K')) : (algebraEvaluation U G : P) = eval₂ (stalkInclusion U.K') U.x G := by
  induction G using MvPolynomial.induction_on with
  | C o => rw [algebraEvaluation, coe_eval₂Hom, eval₂_C, eval₂_C]; rfl
  | add G G' h h' => rw [map_add, AddMemClass.coe_add, h, h', eval₂_add]
  | mul_X G a h =>
    rw [map_mul, MulMemClass.coe_mul, h, eval₂_mul, eval₂_X, algebraEvaluation, coe_eval₂Hom, eval₂_X]; rfl

lemma norm_evaluation_le (G : MvPolynomial (Fin U.M) (stalk U.K')) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ β, ‖stalkInclusion U.K' (G.coeff β)‖ ≤ c) : ‖(algebraEvaluation U G : P)‖ ≤ c := by
  rw [evaluation_coe, eval₂_eq]
  refine norm_sum_le _ _ hc fun β _ => ?_
  rw [norm_mul]
  calc _ ≤ c * 1 := by
        refine mul_le_mul (h β) ?_ (norm_nonneg _) hc
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_approxRoot_le a)
    _ = c := mul_one c

lemma norm_evaluation_lt (G : MvPolynomial (Fin U.M) (stalk U.K'))
    (h : ∀ β, ‖stalkInclusion U.K' (G.coeff β)‖ < 1) : ‖(algebraEvaluation U G : P)‖ < 1 := by
  rw [evaluation_coe, eval₂_eq]
  refine norm_sum_lt _ _ one_pos fun β _ => ?_
  rw [norm_mul]
  calc _ ≤ ‖stalkInclusion U.K' (G.coeff β)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_approxRoot_le a)
    _ < 1 := by rw [mul_one]; exact h β

lemma norm_evaluation_le_one (G : MvPolynomial (Fin U.M) (stalk U.K')) : ‖(algebraEvaluation U G : P)‖ ≤ 1 :=
  norm_evaluation_le G zero_le_one fun β => norm_inclusion_le _

lemma norm_evaluation_lt_of_reduction (G : MvPolynomial (Fin U.M) (stalk U.K'))
    (h : map (IsLocalRing.residue (stalk U.K')) G = 0) : ‖(algebraEvaluation U G : P)‖ < 1 := by
  refine norm_evaluation_lt G fun β => ?_
  have := congrArg (coeff β) h
  rw [coeff_map, MvPolynomial.coeff_zero_apply, reduction_eq_zero_iff] at this
  exact this

variable (U) in
noncomputable def evaluation : MvPolynomial (Fin U.M) (PowerSeries (stalk U.K')) →+* PowerSeries P :=
  eval₂Hom (PowerSeries.map (stalkInclusion U.K')) fun a => PowerSeries.C (U.x a)

lemma valuation_evaluation (a : Fin U.M) : evaluation U (∑ l, C (matrixOfSeries B a l) * X l) = B.ψ (algebraVariable U a) := by
  ext n
  rw [derivation_approxRoot, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [evaluation, matrixOfSeries, PowerSeries.coeff_mul_C]

lemma coeff_evaluation (n : ℕ) (Q : MvPolynomial (Fin U.M) (PowerSeries (stalk U.K'))) :
    PowerSeries.coeff n (evaluation U Q) = eval₂ (stalkInclusion U.K') U.x (coefficientNorm n Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β f =>
    have hcn : coefficientNorm n (MvPolynomial.monomial β f) = MvPolynomial.monomial β (PowerSeries.coeff n f) := by
      ext γ; rw [coeffNormalization_coeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    have hpr : (β.prod fun a e => (PowerSeries.C (U.x a)) ^ e) =
        PowerSeries.C (β.prod fun a e => U.x a ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [hcn, eval₂_monomial, evaluation, coe_eval₂Hom, eval₂_monomial, hpr, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_map]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, eval₂_add]

lemma seriesMap_evaluation_smul (G : MvPolynomial (Fin U.M) (stalk U.K')) :
    seriesSum (B.ψ (algebraEvaluation U G) - evaluation U (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G))) := by
  induction G using MvPolynomial.induction_on with
  | C o =>
    intro n
    rw [algebraEvaluation, coe_eval₂Hom, eval₂_C, map_C, DimensionThree.substitution, aeval_C, evaluation, coe_eval₂Hom,
      algebraMap_eq, eval₂_C, PowerSeries.map_C, map_sub, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [B.zero, if_pos rfl]
      show ‖(stalkInclusion U.K' o) - stalkInclusion U.K' o‖ < 1
      rw [sub_self, norm_zero]; exact one_pos
    · rw [if_neg hn.ne', sub_zero]
      exact norm_derivation_extensionField_lt B (o : U.K') (norm_inclusion_le o) n hn
  | add G G' hG hG' =>
    rw [map_add, map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact isSmall_add hG hG'
  | mul_X G a hG =>
    rw [map_mul, map_mul, map_mul, map_mul, map_X, DimensionThree.substitution, aeval_X, ← DimensionThree.substitution, map_mul, valuation_evaluation]
    have : B.ψ (algebraEvaluation U G) * B.ψ (algebraEvaluation U (X a)) - evaluation U (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G)) * B.ψ (algebraVariable U a) =
        (B.ψ (algebraEvaluation U G) - evaluation U (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G))) * B.ψ (algebraVariable U a) := by
      rw [algebraEvaluation, coe_eval₂Hom, eval₂_X]; ring
    rw [this]
    exact isSmall_mul_isBounded hG fun n => (norm_derivation_le B n _).trans (norm_approxRoot_le a)

lemma evaluation_approx_dist (G : MvPolynomial (Fin U.M) (stalk U.K')) (n : ℕ) :
    ‖PowerSeries.coeff n (B.ψ (algebraEvaluation U G)) - (algebraEvaluation U (coefficientNorm n (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G))) : P)‖ < 1 := by
  have := seriesMap_evaluation_smul B G n
  rwa [map_sub, coeff_evaluation, ← evaluation_coe] at this

lemma reduction_coeffSeq (G : MvPolynomial (Fin U.M) (stalk U.K')) (n : ℕ) :
    map (IsLocalRing.residue (stalk U.K')) (coefficientNorm n (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G))) =
      coefficientNorm n (DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C (map (IsLocalRing.residue (stalk U.K')) G))) := by
  rw [← coeffNormalization_map, map_substitution, map_map, map_map]
  have : (PowerSeries.map (IsLocalRing.residue (stalk U.K'))).comp (PowerSeries.C (R := stalk U.K')) =
      (PowerSeries.C).comp (IsLocalRing.residue (stalk U.K')) := RingHom.ext fun o => by simp
  rw [this]; rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
