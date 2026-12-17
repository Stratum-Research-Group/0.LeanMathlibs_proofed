import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltRootsNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
section
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_neg (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_congr (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {a b : WittVector p O} {t : ℝ≥0}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a - b) ≤ t) : max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a) t = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b) t := by
  obtain ⟨-, -, hadd, -⟩ := hN ξ hξ
  have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (b - a) ≤ t := by rw [← neg_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_neg V hN hξ]; exact h
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (b + (a - b)) := by rw [add_sub_cancel]
      _ ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a - b)) := hadd _ _
      _ ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b) t := max_le_max le_rfl h
  · refine max_le ?_ (le_max_right _ _)
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a + (b - a)) := by rw [add_sub_cancel]
      _ ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (b - a)) := hadd _ _
      _ ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a) t := max_le_max le_rfl h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.valuation_constantCoeff_lt_one_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hx
  have hp0 : WittVector.constantCoeff ((p : WittVector p O) * w) = 0 := by
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_mul, map_add, hp0, add_zero, WittVector.constantCoeff_apply (WittVector.teichmuller p a),
    WittVector.teichmuller_coeff_zero, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_boundaryMonomial_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN _ hξ
  let μ : WittVector p O →* ℝ≥0 :=
    { toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)), map_one' := hunit 1 isUnit_one, map_mul' := hmul }
  show μ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i)
  rw [map_prod j, map_prod μ, map_prod V.v]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    congr 1
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (C.coord i)) = _
    rw [hjw, hmul, hTm, hunit w hw, mul_one]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

end
end

section
open NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.tilt_of_same_center (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (hξu : ∀ (f g : Λ →+* WittVector p O) (ξ : WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ →
      (∀ a, f a - g a ∈ Ideal.span {ξ}) → f = g)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j) (τ' : D.S →+* O)
    (jτ' : D.S →+* WittVector p O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ') (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p)) :
    ∃ τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb, D.IsChartTiltOf V τP τ' ∧ D.Corresponds V P τP := by
  obtain ⟨-, hΛ, ⟨τ₀, hL⟩, hD, -, -⟩ := id hP
  have hjΛ : jτ'.comp D.algΛ = algebraMap Λ (WittVector p O) := hξu _ _ (j (D.C.equation p)) hD (fun a => by
    rw [RingHom.comp_apply, ← hΛ a, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (hS.2 _))
  have hcc : ∀ x, WittVector.constantCoeff (jτ' x) = τ' x := fun x => RingHom.congr_fun hT.1 x
  have hkb : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ' s = algebraMap kb O a := by
    intro a s hs
    obtain ⟨b, rfl⟩ := hred a
    rw [hRC.2.1 b] at hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.apply_eq_apply_of_mk_eq_mk D τ' hs, ← hcc,
      show jτ' (D.algΛ b) = algebraMap Λ (WittVector p O) b from RingHom.congr_fun hjΛ b, hRC.1 b]
  obtain ⟨τP, hτP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D τ' hkb ht
  refine ⟨τP, hτP, j, τ', hP, hτP, ?_⟩
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation V D.n D.S hN hAC D.C j jτ' τ₀ τ' hL hD ht hT).2
  refine ⟨fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.valuation_constantCoeff_lt_one_of_mem_span V hD (hS.2 s), ?_⟩
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C jτ' j = 0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    apply le_antisymm _ zero_le
    refine Finset.sup_le fun i _ => ?_
    rw [((hN _ hD).2.2.2.2.1 _).2 (hS.2 _), zero_div]
  rw [h0]
  exact zero_le

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
