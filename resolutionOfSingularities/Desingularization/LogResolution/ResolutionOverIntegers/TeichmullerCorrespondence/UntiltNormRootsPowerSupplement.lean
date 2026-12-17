import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPower
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPowerSupplement
section
open NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (x : WittVector p O) (e : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ e) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ e := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  let μ : WittVector p O →* ℝ≥0 :=
    { toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ, map_one' := hunit 1 isUnit_one, map_mul' := hmul }
  exact map_pow μ x e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_eq_of_sub_mem_span_prod_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (j : D.S →+* WittVector p O)
    (τ₀ : Fin D.n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p))) (N : ℕ) {s s' y : D.S}
    (h : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) s - Ideal.Quotient.mk _ s' =
      Ideal.Quotient.mk _ ((∏ i, D.C.coord i ^ D.C.α i) ^ N * y)) :
    max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j s)) (V.v (∏ i, τ₀ i ^ D.C.α i) ^ N) =
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j s')) (V.v (∏ i, τ₀ i ^ D.C.α i) ^ N) := by
  obtain ⟨-, hmul, -, -, -, -, hcong, -, -, -, -⟩ := hN _ hD
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_congr V hN hD ?_
  rw [← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have h1 : j s - j s' - j ((∏ i, D.C.coord i ^ D.C.α i) ^ N * y) ∈ Ideal.span {j (D.C.equation p)} := by
    rw [← map_sub, ← map_sub, hz, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hcong _ _ h1, map_mul, hmul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_pow V hN hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_boundaryMonomial_eq V hN D.C j τ₀ hL hD]
  exact mul_le_of_le_one_right zero_le ((hN _ hD).2.2.2.2.2.1 _)

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPowerSupplement
