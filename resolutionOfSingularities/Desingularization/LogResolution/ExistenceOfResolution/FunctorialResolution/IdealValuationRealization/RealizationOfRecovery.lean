import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationOfRecovery
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affineNorm_nonneg {V : Scheme.{u}} (U : V.affineOpens) (w : Valuation Γ(V, U) ℝ≥0) (hw : ∀ a, w a ≤ 1)
    (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.le_idealSupNorm (U := U) (w := w) hw (J := J) (a := 0) (J.ideal U).zero_mem
  simp only [map_zero, NNReal.coe_zero] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_exp_neg_one_of_neg_log_max_eq {a : ℝ} (ha : 0 ≤ a) (h : -Real.log (max a (Real.exp (-((2 : ℕ) : ℝ)))) = 1) :
    a = Real.exp (-1) := by
  have hpos : 0 < max a (Real.exp (-((2 : ℕ) : ℝ))) := lt_max_of_lt_right (Real.exp_pos _)
  have hm : max a (Real.exp (-((2 : ℕ) : ℝ))) = Real.exp (-1) := by
    rw [← Real.exp_log hpos]; congr 1; linarith
  have hlt : Real.exp (-((2 : ℕ) : ℝ)) < Real.exp (-1) := by
    rw [Real.exp_lt_exp]; push_cast; norm_num
  rcases le_total a (Real.exp (-((2 : ℕ) : ℝ))) with h1 | h1
  · rw [max_eq_right h1] at hm; linarith
  · rw [max_eq_left h1] at hm; exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_zero_of_forall_neg_log_max_eq {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ M : ℕ, -Real.log (max a (Real.exp (-(M : ℝ)))) = M) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / a)
  have h1 : max a (Real.exp (-(M : ℝ))) = Real.exp (-(M : ℝ)) := by
    have hpos : 0 < max a (Real.exp (-(M : ℝ))) := lt_max_of_lt_right (Real.exp_pos _)
    rw [← Real.exp_log hpos]; congr 1; linarith [h M]
  have h2 : a ≤ Real.exp (-(M : ℝ)) := h1 ▸ le_max_left _ _
  have h3 : Real.exp (-(M : ℝ)) < a := by
    have e1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    rw [Real.exp_neg]
    have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
    rw [inv_lt_comm₀ (Real.exp_pos _) ha']
    rw [one_div] at hM
    linarith
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_valuation_realization_of (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ValuationRecovery.{u} p) (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineNormRealization.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AxiomaticCoordinatesRealized.{u} p := by
  intro E φ hφ
  obtain ⟨U, w, hw1, hf⟩ := hR E φ hφ
  have hTφ : φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E, 2) = min 1 ((2 : ℕ) : ℝ) := Set.mem_iInter.1 hφ.1.2 2
  have hIφ : ∀ M : ℕ, φ (E.I, M) = M := fun M => Set.mem_iInter.1 hφ.2 M
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w E.boundaryIdeal = Real.exp (-1) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_exp_neg_one_of_neg_log_max_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affineNorm_nonneg U w hw1 _)
    have := hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E) 2
    rw [hTφ] at this
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E = E.boundaryIdeal := rfl
    rw [← e, ← this]; norm_num
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w E.I = 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_zero_of_forall_neg_log_max_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affineNorm_nonneg U w hw1 _) fun M => by rw [← hf, hIφ]
  obtain ⟨P, hP, hPJ⟩ := hZ E U w hw1 hT hI
  refine ⟨P, hP, ?_⟩
  have ht : ((P.boundaryNorm : ℝ≥0) : ℝ) = Real.exp (-1) := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_principal p E.EE P.Coefficients P.valuation P.chart P.point hP.2.2.2.1 E.boundaryFunction
    have e : Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction}) = E.boundaryIdeal := rfl
    rw [e, hPJ, hT] at h
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm P.valuation P.chart P.point E.boundaryFunction : ℝ≥0) : ℝ) = _
    exact h.symm
  funext x
  obtain ⟨J, M⟩ := x
  show Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm P.valuation P.chart P.point J) ((P.boundaryNorm : ℝ) ^ M)) / Real.log (P.boundaryNorm : ℝ) = φ (J, M)
  rw [ht, hPJ, hf J M, Real.log_exp, ← Real.exp_nat_mul]
  have e2 : (M : ℝ) * (-1) = -(M : ℝ) := by ring
  rw [e2, div_neg, div_one]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationOfRecovery
