import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.ConstantCoefficientValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.SpecializationMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairedPolydiscPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.TeichmullerRescaling
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.TiltReesPrimes
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.apply_eq_algebraMap_of_mk_eq (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (σ : D.S →+* O) :
    ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → σ s = algebraMap kb O a := by
  intro a s hs
  obtain ⟨m, rfl⟩ := hkb a
  rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : D.S)})) m, Ideal.Quotient.eq,
    Ideal.mem_span_singleton'] at hs
  obtain ⟨c, hc⟩ := hs
  have e : s = (m : D.S) + c * p := by rw [hc]; ring
  rw [map_natCast, e, map_add, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero O p, mul_zero, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.maxNorm_le_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ≤ 1 := by
  obtain ⟨w, hwv, -, hle1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_localSeminorm_eq_tiltPoint V D τP τ hτ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm
  exact Real.iSup_le (fun f => Real.iSup_le (fun hf => by rw [← hwv]; exact hle1 f (hTb f hf)) zero_le_one)
    zero_le_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_sub_lt_maxNorm_pow_of_mem_integralClosure (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (ρ : Fin D.n → ℝ) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1)
    (hconst : ∀ τQ τ', D.IsChartTiltOf V τQ τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C τ τ' ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τQ Tb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb)
    (τ' : D.S →+* O) (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C τ τ' ρ) (d : ℕ) (h : Kb) (hR : h ∈ D.Rb)
    (hi : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb))
    (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ιb ⟨h, hR⟩) (hB : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d) :
    (V.v (τ' s - τ s) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d := by
  obtain ⟨_, -, htp, -⟩ := id hτ
  obtain ⟨j, hj, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift D.n D.S D.C τ
  obtain ⟨J, hG⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension D.n D.S D.C j).1
  have hr : ∀ i, ∃ r : O, (V.v r : ℝ) = ρ i := fun i => by
    obtain ⟨r, hr⟩ := V.exists_val (Real.toNNReal (ρ i)) (Real.toNNReal_pos.2 (hρ i).1)
      (Real.toNNReal_le_one.2 (hρ i).2)
    exact ⟨r, by rw [hr, Real.coe_toNNReal _ (hρ i).1.le]⟩
  choose r hr using hr
  have hB1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d ≤ 1 :=
    pow_le_one₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg V τP)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.maxNorm_le_one V D τP τ hτ Tb hTb)
  obtain ⟨a, ha⟩ := V.exists_val (Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d)) (Real.toNNReal_pos.2 hB)
    (Real.toNNReal_le_one.2 hB1)
  have ha' : (V.v a : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d := by rw [ha, Real.coe_toNNReal _ hB.le]
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha'; simp at ha'; linarith
  have hbd : ∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ →
      V.v (WittVector.constantCoeff (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J s)))) ≤ V.v a := by
    intro ε ψ hψ
    have hψ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.isOpenUnitBallPoint_rescale r ε ψ hψ
    obtain ⟨τQ, hτQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.apply_eq_algebraMap_of_mk_eq hkb D _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isTiltPoint_specialization V hj hG hψ' htp)
    have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_mem_tiltPolydisc V hj hG htp ρ r hr hρ ε hψ.1 hψ'
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τQ _ hτQ ⟨h, hR⟩ s hs
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltSeminorm_le_pow_of_mem_idealIntegralClosure V D τQ _ hτQ Tb hTb d h hR hi
    rw [hconst τQ _ hτQ hp, h1] at h2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller]
    have : (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J (ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))) s) : ℝ)
        ≤ V.v a := by
      rw [ha']; exact h2
    exact_mod_cast this
  obtain ⟨b, hb, hsig⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.exists_ballPoint_specialization_eq V hj hG htp ρ r hr hρ τ' hin
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V D.n b hb
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_constantCoeff_sub_lt_of_le V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller r (J s)) a ha0 hbd hψ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.constantCoeff_rescaleTeichmuller, hG.1 s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.apply_rescaleTeichmuller] at hm
  have e : WittVector.constantCoeff
      ((ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))) (J s)) = τ' s := by
    rw [← hsig ψ hψ]; rfl
  rw [e] at hm
  rw [← ha']
  exact_mod_cast hm
end
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltReesPrimesEqOfMaxNormConst_of_natCast_surjective (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPolydiscPointsArePaired V Λ kb := by
  intro _ K Kb _ _ _ _ _ _ D Tb ρ τP τ _ hTb _ hτ hρ hconst τQ τ' hτQ hin
  have hc0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg V τP)
  have hQ := hconst τQ τ' hτQ hin
  have main : ∀ (d : ℕ) (h : Kb) (hR : h ∈ D.Rb),
      h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb) →
      0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d → ∃ s : D.S, τP.seminorm h = (V.v (τ s) : ℝ) ∧ τQ.seminorm h = (V.v (τ' s) : ℝ) ∧
        (V.v (τ' s - τ s) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d := by
    intro d h hR hi hB
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨h, hR⟩)
    exact ⟨s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ hτ ⟨h, hR⟩ s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τQ τ' hτQ ⟨h, hR⟩ s hs,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_sub_lt_maxNorm_pow_of_mem_integralClosure V hkb D Tb hTb ρ τP τ hτ hρ hconst τ' hin d h hR hi s hs hB⟩
  refine ⟨fun d h hR hi hlt => ?_, fun d h hR hi hlt => ?_⟩
  · rw [hQ]
    rcases (pow_nonneg hc0 d).lt_or_eq with hB | hB
    · obtain ⟨s, hP, hQv, hk⟩ := main d h hR hi hB
      rw [hP] at hlt
      rw [hQv]
      have e : τ' s = τ s + (τ' s - τ s) := by ring
      have := Valuation.map_add V.v (τ s) (τ' s - τ s)
      rw [← e] at this
      have : (V.v (τ' s) : ℝ) ≤ max (V.v (τ s) : ℝ) (V.v (τ' s - τ s) : ℝ) := by exact_mod_cast this
      exact lt_of_le_of_lt this (max_lt hlt hk)
    · rw [← hB] at hlt; exact absurd hlt (not_lt.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg V τP h))
  · rw [hQ] at hlt
    rcases (pow_nonneg hc0 d).lt_or_eq with hB | hB
    · obtain ⟨s, hP, hQv, hk⟩ := main d h hR hi hB
      rw [hQv] at hlt
      rw [hP]
      have e : τ s = τ' s - (τ' s - τ s) := by ring
      have := Valuation.map_sub V.v (τ' s) (τ' s - τ s)
      rw [← e] at this
      have : (V.v (τ s) : ℝ) ≤ max (V.v (τ' s) : ℝ) (V.v (τ' s - τ s) : ℝ) := by exact_mod_cast this
      exact lt_of_le_of_lt this (max_lt hlt hk)
    · rw [← hB] at hlt; exact absurd hlt (not_lt.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg V τQ h))

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.TiltReesPrimes
