import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.SupremumEqMonomial
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltChartEquation
section
open NNReal
universe u w
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.equation_tiltChart (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p = (p : S) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.equation_eq_of_cofactor_eq_zero rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p} = Ideal.span {(p : S)} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.equation_tiltChart]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.map_equation_tiltChart (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) :
    j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p) = (p : WittVector p O) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.equation_tiltChart, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.isTiltPoint_constantCoeff_of_isLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) j τ₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C (WittVector.constantCoeff.comp j) := by
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isDistinguished_p V)
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (p : WittVector p O) (j (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).α i)) =
      V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (WittVector.constantCoeff.comp j)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  rw [e2] at e1
  refine ⟨fun h0 => hj.2.1 (V.eq_zero _ ?_), ?_⟩
  · rw [← e1, h0, map_zero]
  · rw [e1]; exact hj.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.exists_teichmullerLift_of_isTiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) :
    ∃ j : S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) j (fun i => τ (C.coord i)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p)) ∧
      WittVector.constantCoeff.comp j = τ := by
  obtain ⟨j, hj, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) τ
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) τ j ht hj
  exact ⟨j, h1, h2, hj.1⟩

end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.apply_eq_algebraMap_of_residue (hkbU : ∀ f g : kb →+* O, f = g) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O) :
    ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a := by
  intro a s hs
  have hp : ∀ x ∈ Ideal.span {(p : D.S)}, τ x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
  let τb := Ideal.Quotient.lift (Ideal.span {(p : D.S)}) τ hp
  have : τ s = τb (Ideal.Quotient.mk _ s) := rfl
  rw [this, hs]
  exact RingHom.congr_fun (hkbU (τb.comp D.algkb) (algebraMap kb O)) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltPoint_v_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) {f : Kb} (hf : f ∈ D.Rb) : τP.seminorm f = V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) := by
  obtain ⟨h, -, -, heta⟩ := hτ
  have e := heta ⟨f, hf⟩ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec D hf)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos (h ⟨f, hf⟩)]
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltMax_eq_iSup (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb = ⨆ f ∈ Tb, (V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm
  congr 1; ext f; congr 1; ext hf
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltPoint_v_eq V D τP τ hτ (hTb f hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.exists_tiltPoint_of_isLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hkbU : ∀ f g : kb →+* O, f = g) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) j τ₀) :
    ∃ τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb, D.IsChartTiltOf V τP (WittVector.constantCoeff.comp j) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.apply_eq_algebraMap_of_residue hkbU D _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.isTiltPoint_constantCoeff_of_isLift V D.C j τ₀ hj)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltChartEquation
