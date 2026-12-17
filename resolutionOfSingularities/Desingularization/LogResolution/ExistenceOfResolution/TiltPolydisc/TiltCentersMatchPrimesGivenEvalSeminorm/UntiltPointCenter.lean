import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.TeichmullerCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.KernelAndLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.LocalizedEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointOfEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointCenter
section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltNorm_lt_one_iff_of_corresponds {n : ℕ} {S : Type u} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j : S →+* WittVector p O} {τ : S →+* O}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s) < 1 ↔ V.v (τ s) < 1 := by
  obtain ⟨hT, hmul, hadd, h4, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s - WittVector.teichmuller p (τ s)) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) :=
    (h4 _ _).2 (hC.2.2 s)
  have hϖ : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) < 1 := hC.1.2
  have hneg : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (-(j s - WittVector.teichmuller p (τ s))) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s - WittVector.teichmuller p (τ s)) := by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  constructor
  · intro h
    have e : WittVector.teichmuller p (τ s) = j s + -(j s - WittVector.teichmuller p (τ s)) := by
      ring
    have := hadd (j s) (-(j s - WittVector.teichmuller p (τ s)))
    rw [← e, hT, hneg] at this
    exact lt_of_le_of_lt this (max_lt h (lt_of_le_of_lt hd hϖ))
  · intro h
    have e : j s = (j s - WittVector.teichmuller p (τ s)) + WittVector.teichmuller p (τ s) := by
      ring
    have := hadd (j s - WittVector.teichmuller p (τ s)) (WittVector.teichmuller p (τ s))
    rw [← e, hT] at this
    exact lt_of_le_of_lt this (max_lt (lt_of_le_of_lt hd hϖ) h)

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.exists_untiltPoint_center (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (hσ : Function.Surjective σ')
    (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    (hι : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K))
    (z₂ : Ideal S') (τ₂ : S' →+* O) (τQ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hz₂ : z₂.IsPrime) (hp : (p : S') ∈ z₂)
    (hπ : (∏ l, C'.coord l ^ C'.α l) ∈ z₂) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ₂) (hlt : ∀ s, V.v (τ₂ s) < 1 ↔ s ∈ z₂)
    (hQ : D.IsChartTiltOf V τQ₂ (τ₂.comp L.Φ)) :
    ∃ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K, D.Corresponds V P₂ τQ₂ ∧ ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K, P₂.LiesOver w ∧ w.IsCentredAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z₂.map σ')) := by
  obtain ⟨j₂, hj, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) D.n S' C' τ₂
  obtain ⟨hL', hD'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n S' C' τ₂ j₂ ht hj
  have hC' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.corresponds_of_isTeichmullerLift V C' τ₂ j₂ ht hj).1
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V D.n D.n D.S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC D.C C' L j₂ _ τ₂ hL' hD' hC'
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p))) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hD').2.1
  let g : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p)) := (Ideal.Quotient.mk _).comp j₂
  have hg : ∀ a ∈ RingHom.ker σ', g a = 0 := by
    intro a ha
    rw [hker] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (j₂ (c * C'.equation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let e := RingHom.quotientKerEquivOfSurjective hσ
  let η₀ : A' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p)) := (Ideal.Quotient.lift (RingHom.ker σ') g hg).comp e.symm.toRingHom
  have hη : ∀ s, η₀ (σ' s) = Ideal.Quotient.mk _ (j₂ s) := by
    intro s
    have h1 : e.symm (σ' s) = Ideal.Quotient.mk _ s := by rw [RingEquiv.symm_apply_eq]; rfl
    show Ideal.Quotient.lift (RingHom.ker σ') g hg (e.symm (σ' s)) = _
    rw [h1]; rfl
  have hΛj : ∀ a : Λ, j₂ (L.Φ (D.algΛ a)) = algebraMap Λ (WittVector p O) a := by
    obtain ⟨-, hkb, -, -⟩ := hQ
    have e2 := hRC.2.2 ((j₂.comp L.Φ).comp D.algΛ) (algebraMap Λ (WittVector p O)) (by
      ext a
      show WittVector.constantCoeff (j₂ (L.Φ (D.algΛ a))) =
        WittVector.constantCoeff (algebraMap Λ (WittVector p O) a)
      rw [← RingHom.comp_apply WittVector.constantCoeff j₂, hj.1]
      rw [show τ₂ (L.Φ (D.algΛ a)) = (τ₂.comp L.Φ) (D.algΛ a) from rfl,
        hkb (red a) (D.algΛ a) (hRC.2.1 a).symm, hRC.1 a])
    intro a; exact RingHom.congr_fun e2 a
  have hAlg : ∀ a : Λ, algebraMap Λ A' a = σ' (L.Φ (D.algΛ a)) := by
    intro a; apply Subtype.ext
    rw [hι (D.algΛ a) (algebraMap Λ D.R a) (D.ιΛ a)]; rfl
  have hΛ : ∀ a : Λ, η₀ (algebraMap Λ A' a) = algebraMap Λ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p))) a := by
    intro a; rw [hAlg, hη, hΛj]; rfl
  have hmem : ∀ x : D.R, (x : K) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' _ η₀ hD' hΛ).R := by
    intro x
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
    rw [← hι s x hs.symm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (σ' (L.Φ s)).2
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' _ η₀ hD' hΛ, ⟨j₂.comp L.Φ, τ₂.comp L.Φ, ⟨hmem, fun a => hΛj a, ?_, ?_, ?_, ?_⟩, hQ, hC⟩, ?_⟩
  · obtain ⟨τ₀, hτ₀, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom V D.C C' L j₂ _ hL'
    exact ⟨τ₀, hτ₀⟩
  · have e3 : (j₂.comp L.Φ) (D.C.equation p) = j₂ L.v * j₂ (C'.equation p) := by
      simp [RingHom.comp_apply, L.map_relation, map_mul]
    rw [e3]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul V (L.v_unit.map j₂) hD'
  · have e3 : (j₂.comp L.Φ) (D.C.equation p) = j₂ L.v * j₂ (C'.equation p) := by
      simp [RingHom.comp_apply, L.map_relation, map_mul]
    rw [e3]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j₂) _
  · intro x s hs
    have hx : (⟨(x : K), hmem x⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.kerEval V A' (j₂ (C'.equation p)) η₀)) =
        ⟨((σ' (L.Φ s) : A') : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (σ' (L.Φ s)).2⟩ := Subtype.ext (hι s x hs.symm).symm
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizedEval V A' _ η₀ ⟨(x : K), hmem x⟩ = _
    rw [congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizedEval V A' _ η₀) hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizedEval_coe, hη]; rfl
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.exists_center_untiltPointOfEval V A' _ η₀ hD' hΛ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_isPrime_of_ker_le hσ hz₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.ker_le_of_mem C' hker hp hπ)) (fun a => ?_)
    obtain ⟨s, rfl⟩ := hσ a
    obtain ⟨h1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hD'
    rw [hη, h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltNorm_lt_one_iff_of_corresponds V hD' hC' s, hlt, ← Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.comap_map_of_ker_le hσ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.ker_le_of_mem C' hker hp hπ)]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointCenter
