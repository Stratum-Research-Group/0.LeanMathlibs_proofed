import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallDynamicsHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.NormOneSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.LocalHenselizationPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_gaussVar_eq_norm_var (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) : ‖Z.b j‖ = ‖Y.u‖ := by
  have h1 : ‖Z.b j‖₊ = Y.ru := (Z.gauss.1 j).trans hj
  rw [← coe_nnnorm, ← coe_nnnorm Y.u, h1, (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1]

theorem norm_gaussVar_div_var_eq_one (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) : ‖Z.b j / Y.u‖ = 1 := by
  have hru : 0 < Y.ru := hj ▸ (Z.r_mem j).1
  have hu : ‖Y.u‖ ≠ 0 := by
    rw [← coe_nnnorm, (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1]; exact_mod_cast hru.ne'
  rw [norm_div, norm_gaussVar_eq_norm_var Z hj, div_self hu]

theorem norm_evalConstantsAtRatio_le_one (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (i : Fin X.e) : ‖evalConstantsAtRatio Z j c i‖ ≤ 1 := by
  show ‖Polynomial.aeval (Z.b j / Y.u) (c i)‖ ≤ 1
  exact Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.norm_aeval_le_one (norm_gaussVar_div_var_eq_one Z hj).le (c i) (hc1 i)

theorem norm_aeval_gaussVar_div_var_eq_one (Z : LaterGaussExtension Y) {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (hG : IsGaussTuple (normValuation Ω) K.val (allVars Z) (Fin.cons Y.ru Z.r)) (g : Polynomial k)
    (hg1 : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1) (hg : ∃ n, ‖algebraMap k Ω (g.coeff n)‖ = 1) :
    ‖Polynomial.aeval (Z.b j / Y.u) g‖ = 1 := by
  have hru : 0 < Y.ru := hj ▸ (Z.r_mem j).1
  have hG' : IsGaussTuple (normValuation Ω) K.val (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) (Fin.cons Y.ru Z.r) := hG
  exact Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.norm_aeval_div_eq_one_of_isGaussTuple_cons hG' hru j hj g hg1 hg

theorem specializedParam_identityPoint (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) :
    PushMapsBall.specializedParam Z j c (identityPoint Z) = fun i => evalConstantsAtRatio Z j c i / Y.u := by
  rfl

theorem norm_specializedParam_le (Z : LaterGaussExtension Y) {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (Q : ChartPoint Z) (h0 : ‖Q.2 0‖ = ‖Y.u‖)
    (hb : ‖Q.2 j.succ‖ = ‖Z.b j‖) (i : Fin X.e) : ‖PushMapsBall.specializedParam Z j c Q i‖ ≤ 1 / ‖Y.u‖ := by
  have hω : ‖Q.2 j.succ / Q.2 0‖ = 1 := by rw [norm_div, hb, h0, ← norm_div, norm_gaussVar_div_var_eq_one Z hj]
  show ‖Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0‖ ≤ 1 / ‖Y.u‖
  rw [norm_div, h0]
  gcongr
  exact Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.norm_aeval_le_one hω.le _ (hc1 i)

theorem nnnorm_specializedParam_sub_mul_lt_one (Z : LaterGaussExtension Y) {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (P Q : ChartPoint Z)
    (hP0 : ‖P.2 0 - Y.u‖ < ‖Y.u‖) (hPb : ‖P.2 j.succ - Z.b j‖ < ‖Z.b j‖)
    (hQ0 : ‖Q.2 0 - Y.u‖ < ‖Y.u‖) (hQb : ‖Q.2 j.succ - Z.b j‖ < ‖Z.b j‖) (i : Fin X.e) :
    ‖PushMapsBall.specializedParam Z j c Q i - PushMapsBall.specializedParam Z j c P i‖₊ * Y.ru < 1 := by
  have hru : 0 < Y.ru := hj ▸ (Z.r_mem j).1
  set r := ‖Y.u‖ with hr_def
  have hr : 0 < r := by rw [hr_def, ← coe_nnnorm, (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1]; exact_mod_cast hru
  have hbj : ‖Z.b j‖ = r := norm_gaussVar_eq_norm_var Z hj
  have add_lt : ∀ x y : Ω, ∀ t : ℝ, ‖x‖ < t → ‖y‖ < t → ‖x + y‖ < t := fun x y t hx hy =>
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx hy)
  have near : ∀ x y : Ω, ‖x - y‖ < ‖y‖ → ‖x‖ = ‖y‖ := by
    intro x y h
    have e : x = (x - y) + y := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]
  rw [hbj] at hPb hQb
  have huP : ‖P.2 0‖ = r := near _ _ hP0
  have huQ : ‖Q.2 0‖ = r := near _ _ hQ0
  have hbP : ‖P.2 j.succ‖ = r := (near _ _ (by rw [hbj]; exact hPb)).trans hbj
  have hbQ : ‖Q.2 j.succ‖ = r := (near _ _ (by rw [hbj]; exact hQb)).trans hbj
  have hP00 : P.2 0 ≠ 0 := fun h => by rw [h, norm_zero] at huP; exact hr.ne huP
  have hQSndZeroNe : Q.2 0 ≠ 0 := fun h => by rw [h, norm_zero] at huQ; exact hr.ne huQ
  have hdu : ‖P.2 0 - Q.2 0‖ < r := by
    have e : P.2 0 - Q.2 0 = (P.2 0 - Y.u) + -(Q.2 0 - Y.u) := by ring
    rw [e]; exact add_lt _ _ _ hP0 (by rw [norm_neg]; exact hQ0)
  have hdb : ‖Q.2 j.succ - P.2 j.succ‖ < r := by
    have e : Q.2 j.succ - P.2 j.succ = (Q.2 j.succ - Z.b j) + -(P.2 j.succ - Z.b j) := by ring
    rw [e]; exact add_lt _ _ _ hQb (by rw [norm_neg]; exact hPb)
  have hωP : ‖P.2 j.succ / P.2 0‖ = 1 := by rw [norm_div, hbP, huP, div_self hr.ne']
  have hωQ : ‖Q.2 j.succ / Q.2 0‖ = 1 := by rw [norm_div, hbQ, huQ, div_self hr.ne']
  have hdω : ‖Q.2 j.succ / Q.2 0 - P.2 j.succ / P.2 0‖ < 1 := by
    have e : Q.2 j.succ / Q.2 0 - P.2 j.succ / P.2 0 =
        ((Q.2 j.succ - P.2 j.succ) * P.2 0 + P.2 j.succ * (P.2 0 - Q.2 0)) / (Q.2 0 * P.2 0) := by
      field_simp; ring
    rw [e, norm_div, norm_mul, huQ, huP, div_lt_one (by positivity)]
    refine add_lt _ _ _ ?_ ?_
    · rw [norm_mul, huP]; exact mul_lt_mul_of_pos_right hdb hr
    · rw [norm_mul, hbP]; exact mul_lt_mul_of_pos_left hdu hr
  set cQ := Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i)
  set cP := Polynomial.aeval (P.2 j.succ / P.2 0) (c i)
  have hcP : ‖cP‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.norm_aeval_le_one hωP.le _ (hc1 i)
  have hdc : ‖cQ - cP‖ < 1 :=
    lt_of_le_of_lt (Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.norm_aeval_sub_aeval_le hωQ.le hωP.le _ (hc1 i)) hdω
  have key : ‖cQ / Q.2 0 - cP / P.2 0‖ * r < 1 := by
    have e : cQ / Q.2 0 - cP / P.2 0 = ((cQ - cP) * P.2 0 + cP * (P.2 0 - Q.2 0)) / (Q.2 0 * P.2 0) := by
      field_simp; ring
    have hn : ‖(cQ - cP) * P.2 0 + cP * (P.2 0 - Q.2 0)‖ < r := by
      refine add_lt _ _ _ ?_ ?_
      · rw [norm_mul, huP]; nlinarith [norm_nonneg (cQ - cP)]
      · rw [norm_mul]; nlinarith [norm_nonneg cP, norm_nonneg (P.2 0 - Q.2 0)]
    rw [e, norm_div, norm_mul, huQ, huP, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith
  have key' : ‖PushMapsBall.specializedParam Z j c Q i - PushMapsBall.specializedParam Z j c P i‖ * ‖Y.u‖ < 1 := key
  rw [← (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1]
  exact_mod_cast key'

theorem gaussVar_div_var_mem_ring_of_isMonomial (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (hu : C.IsMonomial Y.u) (hb : C.IsMonomial (Z.b j)) : Z.b j / Y.u ∈ C.R := by
  have hw : normValuation Ω (Z.b j) = normValuation Ω Y.u := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.normValuation_apply, Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.normValuation_apply]; exact NNReal.eq (by simpa using norm_gaussVar_eq_norm_var Z hj)
  exact (Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.div_mem_ring_and_valuation_eq_one_of_isMonomial C hb hu hw).1

theorem gaussVar_div_var_mem_localHenselization (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (hv : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) : Z.b j / Y.u ∈ S := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.div_mem_localHenselization_and_norm_eq_one C' S hS (hv j.succ) (hv 0) (by
    show ‖Z.b j‖ = ‖Y.u‖; exact norm_gaussVar_eq_norm_var Z hj)
  rw [← SetLike.mem_coe, hS]; exact h.1

theorem evalConstantsAtRatio_mem_localHenselization (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (hv : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (i : Fin X.e) :
    evalConstantsAtRatio Z j c i ∈ S := by
  exact Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.aeval_mem_of_norm_coeff_le_one S (gaussVar_div_var_mem_localHenselization Z hj C' S hS hv) (c i) (hc1 i)

end
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
