import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineNormRealization
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_ofIdeal_global_span {V : Scheme.{u}} (U : V.affineOpens) (f : Γ(V, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).ideal U =
      Ideal.span {(V.presheaf.map (homOfLE le_top).op).hom f} := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affineNorm_ofIdeal_global_span {V : Scheme.{u}} (U : V.affineOpens) (w : Valuation Γ(V, U) ℝ≥0)
    (hw : ∀ a, w a ≤ 1) (f : Γ(V, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})) =
      w ((V.presheaf.map (homOfLE le_top).op).hom f) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_ofIdeal_global_span]
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨0, (Ideal.span _).zero_mem⟩)
    rintro r ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    show ((w (c * _) : ℝ≥0) : ℝ) ≤ _
    rw [map_mul]
    exact_mod_cast mul_le_of_le_one_left zero_le (hw c)
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨a, -, rfl⟩
      exact_mod_cast hw a
    · exact ⟨_, Ideal.subset_span rfl, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.valuation_le_of_mem_ofIdeal_global_span {V : Scheme.{u}} (U : V.affineOpens) (w : Valuation Γ(V, U) ℝ≥0)
    (hw : ∀ a, w a ≤ 1) (f : Γ(V, ⊤)) (a : Γ(V, U))
    (ha : a ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).ideal U) :
    w a ≤ w ((V.presheaf.map (homOfLE le_top).op).hom f) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_ofIdeal_global_span] at ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul]
  exact mul_le_of_le_one_left zero_le (hw c)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affine_norm_realization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineNormRealization.{u} p := by
  intro E U w hw hT hI
  have hTw : (w ((E.EE.presheaf.map (homOfLE le_top).op).hom E.boundaryFunction) : ℝ) = Real.exp (-1) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affineNorm_ofIdeal_global_span U w hw E.boundaryFunction]; exact hT
  let P : PrimeSpectrum Γ(E.EE, U) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal w hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime w hw⟩
  have hP : ∀ a, w a < 1 ↔ a ∈ P.asIdeal := fun a => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal (hw := hw)).symm
  have hlt1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hπP : E.boundaryIdeal.ideal U ≤ P.asIdeal := by
    intro a ha
    rw [← hP]
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.valuation_le_of_mem_ofIdeal_global_span U w hw E.boundaryFunction a ha
    have h2 : (w a : ℝ) < 1 := lt_of_le_of_lt (by exact_mod_cast h1) (hTw ▸ hlt1)
    exact_mod_cast h2
  have hπw : ∃ a ∈ E.boundaryIdeal.ideal U, w a ≠ 0 := by
    refine ⟨(E.EE.presheaf.map (homOfLE le_top).op).hom E.boundaryFunction, ?_, ?_⟩
    · show _ ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction})).ideal U
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_ofIdeal_global_span]; exact Ideal.subset_span rfl
    · intro h0
      have : (w ((E.EE.presheaf.map (homOfLE le_top).op).hom E.boundaryFunction) : ℝ) = 0 := by rw [h0]; rfl
      rw [hTw] at this
      exact (Real.exp_pos _).ne' this
  have hz : U.2.fromSpec.base P ∈ (E.boundaryIdeal.support : Set E.EE) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U P E.boundaryIdeal).2 hπP
  have hCRS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.isColoredSncScheme E
  obtain ⟨χ, hχ, hzχ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_strict_chart_of_strict_charts p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p) E.EE E.s E.boundaryIdeal E.colorDivisor hCRS _ hz
  obtain ⟨O, _, _, _, Vp, hAC, hF1, j, hj, hJ⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_chart_point_of_valuation E.EE E.s E.boundaryIdeal E.colorDivisor hCRS χ hχ U w hw P hP hπP hπw hzχ
  have hfn : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction : ℝ≥0) : ℝ) = Real.exp (-1) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_principal p E.EE O Vp χ j hj E.boundaryFunction]
    exact (hJ _).trans hT
  have h0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction := by
    rw [← NNReal.coe_pos, hfn]; exact Real.exp_pos _
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction < 1 := by
    rw [← NNReal.coe_lt_coe, hfn]; exact hlt1
  obtain ⟨χ', j', hs', hj', hTA, hsame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_adapted_strict_chart p E O Vp hAC hF1 χ j hj h0 h1
  have hJ' : ∀ J : E.EE.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J := fun J =>
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p E.EE J O Vp χ χ' j j' hj hj' hsame).symm).trans (hJ J)
  have hfn' : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' E.boundaryFunction : ℝ≥0) : ℝ) = Real.exp (-1) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_principal p E.EE O Vp χ' j' hj' E.boundaryFunction]
    exact (hJ' _).trans hT
  refine ⟨⟨O, Vp, χ', j'⟩, ⟨hAC, hF1, hs', hj', hTA, ?_, ?_, ?_⟩, hJ'⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' E.I = 0
    rw [hJ']; exact hI
  · show 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' E.boundaryFunction
    rw [← NNReal.coe_pos, hfn']; exact Real.exp_pos _
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' E.boundaryFunction < 1
    rw [← NNReal.coe_lt_coe, hfn']; exact hlt1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineNormRealization
