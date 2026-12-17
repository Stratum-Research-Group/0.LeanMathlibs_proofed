import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.ColoringsFromTeichmullerDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.DivisibilityModel

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.rescale_phi_comm {n : ℕ} (c : Fin n → WittVector p O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries.rescale c (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (MvPowerSeries.rescale c h) := by
  have hC : ∀ x : WittVector p O, MvPowerSeries.rescale c (algebraMap (WittVector p O) _ x) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x := by
    intro x
    ext m
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    split_ifs with hm
    · subst hm
      simp
    · simp
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, hC, hC]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_divisibility_model (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h F : MvPowerSeries (Fin n) (WittVector p O))
    (hF : F = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) (hπ : Vp.v π₀ < 1) (a : O) (ha : a ≠ 0)
    (d : MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {F}) (hd : ¬ IsUnit d)
    (hdvd : d ∣ algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {F})
      (WittVector.teichmuller p a)) :
    ∃ b : O, Vp.v b < 1 ∧
      d ∈ Ideal.span {(algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {F})
        (WittVector.teichmuller p b))} := by
  subst hF
  obtain ⟨e, he⟩ := hdvd
  obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨e', rfl⟩ := Ideal.Quotient.mk_surjective e
  have hrel : d' * e' - algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * 1 ∈
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, ← he, Ideal.Quotient.mk_algebraMap, map_one,
      mul_one, sub_self]
  have hMC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp n π₀ a h d' e' 1 hπ ha isUnit_one hrel
  have h0 := hMC 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.constantCoeffAlgHom n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.isOpenUnitBallPoint_constantCoeffAlgHom Vp n)
  obtain ⟨-, b, hb, hbl, -⟩ := h0
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hbl
    exact not_lt_zero hbl
  have hall : ∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ d') ≤ Vp.v b := by
    intro ε ψ hψ
    rw [(hMC ε ψ hψ).1, hb, (hMC 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.constantCoeffAlgHom n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.isOpenUnitBallPoint_constantCoeffAlgHom Vp n)).1]
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall Vp n π₀ h d' b hπ hb0 hall
  refine ⟨b, ?_, ?_⟩
  · refine lt_of_le_of_ne (Vp.le_one b) (fun h1 => hd ?_)
    have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff d') = 1 := by
      rw [← h1, hb, (hMC 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.constantCoeffAlgHom n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.isOpenUnitBallPoint_constantCoeffAlgHom Vp n)).1]
    obtain ⟨w, k, hw, hwk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal Vp n π₀ h d' hπ hn
    have hq : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) d' = Ideal.Quotient.mk _ w := by
      rw [hwk, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)),
        zero_mul, add_zero]
    rw [hq]
    exact hw.map _
  · obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hmem
    rw [Ideal.mem_span_singleton']
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← hxy, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), mul_zero, add_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.DivisibilityModel
