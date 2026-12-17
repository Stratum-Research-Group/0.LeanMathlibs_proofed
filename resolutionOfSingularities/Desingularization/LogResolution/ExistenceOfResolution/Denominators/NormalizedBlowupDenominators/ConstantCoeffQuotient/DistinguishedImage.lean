import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.AdjoinedRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.DistinguishedImage
section

open NNReal

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : Vp.v π₀ < 1) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.map_distinguishedPowerSeries]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller Vp π₀ _ hπ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.map_sub_mem_span_of_mk_eq {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {g g' : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) g = Ideal.Quotient.mk _ g') :
    ψ g - ψ g' ∈ Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hg)
  rw [← map_sub, ← hc, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.untiltNorm_eq_of_mk_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : Vp.v π₀ < 1) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {g g' : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) g = Ideal.Quotient.mk _ g') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g') :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries Vp π₀ h hπ ψ)).2.2.2.2.2.2.1 _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.map_sub_mem_span_of_mk_eq π₀ h ψ hg)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_mk_eq_constantCoeff_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : Vp.v π₀ < 1) (g : MvPowerSeries (Fin n) (WittVector p O)) (x y z : WittVector p O) (d : ℕ)
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) y ≠ 0)
    (h1 : MvPowerSeries.constantCoeff g * y ^ d - z ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
    (h2 : x * y ^ d - z ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) :
    ∃ g', Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) g' = Ideal.Quotient.mk _ g ∧
      MvPowerSeries.constantCoeff g' = x := by
  set ξ := MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) with hξ
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ := by
    rw [hξ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.constantCoeffAlgHom_apply]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries Vp π₀ h hπ _
  have hdom := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hd).2.1
  have hP : (Ideal.span {ξ}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hyP : y ∉ Ideal.span {ξ} := fun hm =>
    hy (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hd).2.2.2.2.1 y).mpr hm)
  have h3 : (MvPowerSeries.constantCoeff g - x) * y ^ d ∈ Ideal.span {ξ} := by
    have hs := Ideal.sub_mem _ h1 h2
    rw [show MvPowerSeries.constantCoeff g * y ^ d - z - (x * y ^ d - z) =
      (MvPowerSeries.constantCoeff g - x) * y ^ d by ring] at hs
    exact hs
  rcases hP.mem_or_mem h3 with h4 | h4
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h4
    refine ⟨g - MvPowerSeries.C t * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h, ?_, ?_⟩
    · rw [Ideal.Quotient.eq]
      rw [show g - MvPowerSeries.C t * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h - g = -(MvPowerSeries.C t) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [map_sub, map_mul, MvPowerSeries.constantCoeff_C, ← hξ, ht]
      ring
  · exact absurd (hP.mem_of_pow_mem d h4) hyP

end

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.DistinguishedImage
