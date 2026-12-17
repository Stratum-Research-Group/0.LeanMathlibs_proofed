import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.CoordinateNonvanishing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.NonUnitsOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.TiltPointCenter
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.exists_tiltPoint_center_of_lift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ kb K Kb : Type u} [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (Rb : Subalgebra kb Kb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentation D Tb Rb C' L Lb A' σ' z δ f₀)
    (z₂ : Ideal S') (j₂ : S' →+* WittVector p O) (τ₀₂ : Fin D.n → O) (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₂ τ₀₂) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (C'.equation p)))
    (hz : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (C'.equation p)) (j₂ s) < 1 ↔ s ∈ z₂) (hP : D.IsChartLiftOf V P₂ (j₂.comp L.Φ)) :
    ∃ (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (Rb₂ : Subalgebra kb Kb), D.Corresponds V P₂ τQ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) τQ Rb₂ ∧ Rb₂ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ∧
      ∀ s' : S', ((σ' s' : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb₂ ↔ s' ∈ z₂ := by
  classical
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨-, -, -, hsub, hsurj, hker, hι7, -, -, -, -, -, -, -, hδ, -, hf0e, hform, -, -, -⟩ := hpack
  have hSO := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC
  choose σ hσ using fun i => hSO _ hd (j₂ (C'.coord i))
  obtain ⟨τ₂, -, hc, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists_of_untiltNormIsValuation V D.n S' hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n S') hAC C' j₂ τ₀₂ σ hl hd hσ
  have hcΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C (j₂.comp L.Φ) (τ₂.comp L.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V D.n D.n D.S S' hN hAC D.C C' L j₂ τ₀₂ τ₂ hl hd hc
  have hkbτ : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → (τ₂.comp L.Φ) s = algebraMap kb O a := by
    intro a s hs
    obtain ⟨k, rfl⟩ := hkb a
    rw [map_natCast] at hs
    rw [map_natCast]
    have : s - (k : D.S) ∈ Ideal.span {(p : D.S)} := Ideal.Quotient.eq.1 (by rw [hs, map_natCast])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
    have h2 := congrArg (τ₂.comp L.Φ) hc
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, map_sub, map_natCast] at h2
    exact sub_eq_zero.1 h2.symm
  obtain ⟨τQ, hτQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D (τ₂.comp L.Φ) hkbτ hcΦ.1
  have hCU : D.Corresponds V P₂ τQ := ⟨_, _, hP, hτQ, hcΦ⟩
  obtain ⟨hRbR, hkb', -, hη⟩ := hτQ
  have hlin : τQ.IsLinearOverBase := by
    intro a h
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.algkb a)
    have := hη (algebraMap kb D.Rb a) s (by rw [hs, D.ιkb])
    rw [← hkb' a s hs, ← this]
    rfl
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase V τQ hlin
  have hτe : τ₂ (∏ l, C'.coord l ^ δ l) ≠ 0 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro l _
    rw [map_pow]
    by_cases hlx : l ∈ C'.xs
    · exact pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.coord_ne_zero_of_tiltUniformizer_ne_zero hc.1.1 hlx)
    · rw [hδ l hlx, pow_zero]; exact one_ne_zero
  have hval : ∀ s' : S', ∃ h : ((σ' s' : A') : Kb) ∈ τQ.R,
      τQ.η ⟨_, h⟩ = algebraMap O (FractionRing O) (τ₂ s') := by
    intro s'
    obtain ⟨m, u, a, a₁, hu, ha, ha₁, -, -, hua₁, hua⟩ := hform s'
    obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨a, ha⟩)
    obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨a₁, ha₁⟩)
    have hsa' := hι7 sa ⟨a, ha⟩ hsa.symm
    have hs₁' := hι7 s₁ ⟨a₁, ha₁⟩ hs₁.symm
    have hne : τ₂ (L.Φ s₁) ≠ 0 :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.apply_ne_zero_of_eq_pow_mul_unit V A' σ' hsurj hker τ₂ f₀ _ hf0e hτe u hu m (L.Φ s₁) (by rw [hs₁', hua₁])
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.tiltPoint_eval_eq_of_mul_eq V A' σ' hker τ₂ τQ s' a a₁ (hRbR ⟨a, ha⟩) (hRbR ⟨a₁, ha₁⟩) (L.Φ sa) (L.Φ s₁) hsa' hs₁'
      (hη ⟨a, ha⟩ sa hsa) (hη ⟨a₁, ha₁⟩ s₁ hs₁) hne (by rw [← hua₁]; exact hua)
  have hwv : ∀ s' : S', w.v ((σ' s' : A') : Kb) = (V.v (τ₂ s') : ℝ) := by
    intro s'
    obtain ⟨h, hh⟩ := hval s'
    rw [hw.2]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
    rw [dif_pos h, hh, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]
  have hle : A' ≤ w.R := by
    intro y hy
    obtain ⟨s', hs'⟩ := hsurj ⟨y, hy⟩
    rw [hw.1]
    have := (hval s').1
    rwa [hs'] at this
  obtain ⟨Rb₂, hspec, hcen⟩ := hPk.cen_ex hle (fun f hf => by
    obtain ⟨s', hs'⟩ := hsurj ⟨f, hf⟩
    have := hwv s'
    rw [hs'] at this
    rw [this]; exact_mod_cast V.le_one _)
  refine ⟨τQ, Rb₂, hCU, ⟨hsub hspec, w, hw, hcen⟩, hspec, fun s' => ?_⟩
  have hmem : ((σ' s' : A') : Kb) ∈ Rb₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.le_of_mem_spec hspec (σ' s').2
  have h1 := (hcen.2 _ hmem).2
  rw [hwv s'] at h1
  rw [← hz s', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.untiltNorm_lt_one_iff V hN hc hd s', ← NNReal.coe_lt_one, h1]
  exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.TiltPointCenter
