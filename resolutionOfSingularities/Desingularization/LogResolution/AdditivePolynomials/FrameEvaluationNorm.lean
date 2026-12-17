import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.ReducedDerivativeMatrix
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

variable (U) in
noncomputable def integersToAffinoid : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' →+* U.AA :=
  (integersToField U.K').codRestrict U.AA fun a => mem_adjoinRangeClosure_of_mem_coeffField (a : U.K').2

variable (U) in
noncomputable def evalFrame : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K') →+* U.AA := eval₂Hom (integersToAffinoid U) (frameAffinoid U)

lemma coe_evalFrame (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) : (evalFrame U G : P) = eval₂ (integersToField U.K') U.x G := by
  induction G using MvPolynomial.induction_on with
  | C o => rw [evalFrame, coe_eval₂Hom, eval₂_C, eval₂_C]; rfl
  | add G G' h h' => rw [map_add, AddMemClass.coe_add, h, h', eval₂_add]
  | mul_X G a h =>
    rw [map_mul, MulMemClass.coe_mul, h, eval₂_mul, eval₂_X, evalFrame, coe_eval₂Hom, eval₂_X]; rfl

lemma norm_evalFrame_le (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ β, ‖integersToField U.K' (G.coeff β)‖ ≤ c) : ‖(evalFrame U G : P)‖ ≤ c := by
  rw [coe_evalFrame, eval₂_eq]
  refine norm_sum_le_of_forall_le _ _ hc fun β _ => ?_
  rw [norm_mul]
  calc _ ≤ c * 1 := by
        refine mul_le_mul (h β) ?_ (norm_nonneg _) hc
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_frame_le_one a)
    _ = c := mul_one c

lemma norm_evalFrame_lt_one (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))
    (h : ∀ β, ‖integersToField U.K' (G.coeff β)‖ < 1) : ‖(evalFrame U G : P)‖ < 1 := by
  rw [coe_evalFrame, eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun β _ => ?_
  rw [norm_mul]
  calc _ ≤ ‖integersToField U.K' (G.coeff β)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_frame_le_one a)
    _ < 1 := by rw [mul_one]; exact h β

lemma norm_evalFrame_le_one (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) : ‖(evalFrame U G : P)‖ ≤ 1 :=
  norm_evalFrame_le G zero_le_one fun β => norm_integersToField_le_one _

lemma norm_evalFrame_lt_one_of_map_residue_eq_zero (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))
    (h : map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G = 0) : ‖(evalFrame U G : P)‖ < 1 := by
  refine norm_evalFrame_lt_one G fun β => ?_
  have := congrArg (coeff β) h
  rw [coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff_norm_lt_one] at this
  exact this

variable (U) in
noncomputable def evalFramePowerSeries : MvPolynomial (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) →+* PowerSeries P :=
  eval₂Hom (PowerSeries.map (integersToField U.K')) fun a => PowerSeries.C (U.x a)

lemma evalFramePowerSeries_sum_eq_flow_frameAffinoid (a : Fin U.M) : evalFramePowerSeries U (∑ l, C (derivativeMatrixSeries B a l) * X l) = B.ψ (frameAffinoid U a) := by
  ext n
  rw [coeff_flow_frameAffinoid, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [evalFramePowerSeries, derivativeMatrixSeries, PowerSeries.coeff_mul_C]

lemma coeff_evalFramePowerSeries (n : ℕ) (Q : MvPolynomial (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))) :
    PowerSeries.coeff n (evalFramePowerSeries U Q) = eval₂ (integersToField U.K') U.x (coeffwiseCoeff n Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β f =>
    have hcn : coeffwiseCoeff n (monomial β f) = monomial β (PowerSeries.coeff n f) := by
      ext γ; rw [coeff_coeffwiseCoeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    have hpr : (β.prod fun a e => (PowerSeries.C (U.x a)) ^ e) =
        PowerSeries.C (β.prod fun a e => U.x a ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [hcn, eval₂_monomial, evalFramePowerSeries, coe_eval₂Hom, eval₂_monomial, hpr, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_map]
  | add Q Q' hQ hQ' => rw [map_add, map_add, hQ, hQ', map_add, eval₂_add]

lemma coeffsNormLtOne_flow_evalFrame_sub (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    CoeffsNormLtOne (B.ψ (evalFrame U G) - evalFramePowerSeries U (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) := by
  induction G using MvPolynomial.induction_on with
  | C o =>
    intro n
    rw [evalFrame, coe_eval₂Hom, eval₂_C, map_C, WoundFrames.linearSubst, aeval_C, evalFramePowerSeries, coe_eval₂Hom,
      algebraMap_eq, eval₂_C, PowerSeries.map_C, map_sub, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [B.zero, if_pos rfl]
      show ‖(integersToField U.K' o) - integersToField U.K' o‖ < 1
      rw [sub_self, norm_zero]; exact one_pos
    · rw [if_neg hn.ne', sub_zero]
      exact norm_coeff_flow_ofSubfield_lt_one B (o : U.K') (norm_integersToField_le_one o) n hn
  | add G G' hG hG' =>
    rw [map_add, map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact coeffsNormLtOne_add hG hG'
  | mul_X G a hG =>
    rw [map_mul, map_mul, map_mul, map_mul, map_X, WoundFrames.linearSubst, aeval_X, ← WoundFrames.linearSubst, map_mul, evalFramePowerSeries_sum_eq_flow_frameAffinoid]
    have : B.ψ (evalFrame U G) * B.ψ (evalFrame U (X a)) - evalFramePowerSeries U (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G)) * B.ψ (frameAffinoid U a) =
        (B.ψ (evalFrame U G) - evalFramePowerSeries U (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) * B.ψ (frameAffinoid U a) := by
      rw [evalFrame, coe_eval₂Hom, eval₂_X]; ring
    rw [this]
    exact coeffsNormLtOne_mul_of_coeffsNormLeOne hG fun n => (norm_coeff_flow_le B n _).trans (norm_frame_le_one a)

lemma norm_coeff_flow_evalFrame_sub_lt_one (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (n : ℕ) :
    ‖PowerSeries.coeff n (B.ψ (evalFrame U G)) - (evalFrame U (coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) : P)‖ < 1 := by
  have := coeffsNormLtOne_flow_evalFrame_sub B G n
  rwa [map_sub, coeff_evalFramePowerSeries, ← coe_evalFrame] at this

lemma map_residue_coeffwiseCoeff_linearSubst (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (n : ℕ) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G))) =
      coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C (map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G))) := by
  rw [← coeffwiseCoeff_map, map_linearSubst, map_map, map_map]
  have : (PowerSeries.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'))).comp (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) =
      (PowerSeries.C).comp (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) := RingHom.ext fun o => by simp
  rw [this]; rfl

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
