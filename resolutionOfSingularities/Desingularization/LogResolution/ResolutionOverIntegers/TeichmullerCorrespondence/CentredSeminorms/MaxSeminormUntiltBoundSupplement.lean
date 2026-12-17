import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.TeichmullerCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherenceOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBoundSupplement
section
open NNReal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_nonneg {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (f : K) : 0 ≤ P.seminorm f :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P).nonneg f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_le_maxSeminorm_of_mem {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (T : Finset K) {f : K} (hf : f ∈ T) : P.seminorm f ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T _ hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.maxSeminorm_nonneg {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (T : Finset K) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_nonneg P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.mem_support_and_seminorm_le_one_of_isChartLiftOf {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O)
    (hP : D.IsChartLiftOf V P j) : ∀ x ∈ D.R, x ∈ P.R ∧ P.seminorm x ≤ 1 := by
  intro x hx
  obtain ⟨hR, -⟩ := id hP
  exact ⟨hR ⟨x, hx⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_le V D P j hP ⟨x, hx⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_le_maxSeminorm_pow_of_mem_idealIntegralClosure {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O)
    (hP : D.IsChartLiftOf V P j) (T : Finset K) (hT : ∀ f ∈ T, f ∈ D.R) (d : ℕ) (h : K) (hh : h ∈ D.R)
    (hi : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K)) :
    P.seminorm h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d := by
  let w := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  have hR : ∀ x ∈ D.R, x ∈ w.R ∧ w.v x ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.mem_support_and_seminorm_le_one_of_isChartLiftOf D P j hP
  have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.maxSeminorm_nonneg P T
  have hTw : (T : Set K) ⊆ w.R := fun f hf => (hR f (hT f hf)).1
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.mem_point_and_toFun_le_pow_of_mem_span_pow w D.R hR hTw ht (fun g hg => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_le_maxSeminorm_of_mem P T hg) d
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.toFun_le_of_mem_idealIntegralClosure w D.R hR (I := ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K))
    (fun x hx => (hb x hx).1) (hR h hh).1 hi (pow_nonneg ht d) (fun g hg => (hb g hg).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_untiltUniformizer_pow_le_maxSeminorm {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O)
    (hP : D.IsChartLiftOf V P j) (T : Finset K) (hT : ∀ f ∈ T, f ∈ D.R) (M : ℕ) (c : T → K)
    (hc : ((D.πR : K)) ^ M = ∑ f : T, c f * f) (hcR : ∀ f, c f ∈ D.R) :
    P.seminorm ((D.πR : D.R) : K) ^ M ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T := by
  let w := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  have hR : ∀ x ∈ D.R, x ∈ w.R ∧ w.v x ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.mem_support_and_seminorm_le_one_of_isChartLiftOf D P j hP
  have h1 : w.v (((D.πR : D.R) : K) ^ M) = w.v ((D.πR : D.R) : K) ^ M := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.toFun_pow (hR _ D.πR.2).1 M
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.sum_mem_and_toFun_sum_le (w := w) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.maxSeminorm_nonneg P T) Finset.univ (fun f : T => c f * f) (fun f _ => by
    have hf := hT f f.2
    refine ⟨mul_mem (hR _ (hcR f)).1 (hR _ hf).1, ?_⟩
    show w.v (c f * f) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T
    rw [w.mul _ (hR _ (hcR f)).1 _ (hR _ hf).1]
    calc w.v (c f) * w.v f ≤ 1 * w.v f := mul_le_mul_of_nonneg_right (hR _ (hcR f)).2 (w.nonneg _)
      _ = P.seminorm f := one_mul _
      _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_le_maxSeminorm_of_mem P T f.2)
  rw [← hc, h1] at h2
  exact h2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.exists_untiltPoint_isChartLiftOf_of_isChartTiltOf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O) (h : D.IsChartTiltOf V τP τ) :
    ∃ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O), D.IsChartLiftOf V P j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ j ∧ D.Corresponds V P τP ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
  obtain ⟨j, hj, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) D.n D.S D.C τ
  have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ := h.2.2.1
  obtain ⟨hL, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n D.S D.C τ j htp hj
  have hΛ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.apply_baseRingHom_eq_algebraMap_of_isTeichmullerLift V red D hRC τ h.2.1 j hj
  obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift_of_untiltFieldIsValued V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hAC D j _ hΛ hL hD
  obtain ⟨hc, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.corresponds_of_isTeichmullerLift V D.C τ j htp hj
  exact ⟨P, j, hP, hj, ⟨j, τ, hP, h, hc⟩, hc, hu⟩

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBoundSupplement
