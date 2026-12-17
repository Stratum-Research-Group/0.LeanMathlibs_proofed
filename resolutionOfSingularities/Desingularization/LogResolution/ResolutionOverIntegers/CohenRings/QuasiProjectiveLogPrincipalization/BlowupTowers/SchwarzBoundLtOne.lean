import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnTorusFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerTopIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
universe u

theorem schwarzBoundOnClosedBallsLtOne (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    SchwarzBoundOnClosedBallsLtOne Λ p κ red s t φ := by
  intro K _ _ _ jF F O _ _ _ Vp hOP hAC V I J D T If r₀ M L tw i hi P hPi hP0
  have hBW : FrobeniusLiftBase Λ p κ red s t φ := hOP.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hBW
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hBW
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hBW
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hBW hFN
  have hP := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hBW
  have hN := BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hBW hFN
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨hw0, hIf, -, -, hT⟩ := tw
  have hst : ∀ k < L, ∀ R ∈ V (k + 1), ∃ R₀ ∈ V k, Dominates R R₀ := by
    intro k hk' R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT k hk').2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ k ≤ i, ∃ R ∈ V k, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P i hi hPi.1.2.2.1
  have hov := WindowHypotheses.liesOver_zero hst
  have hopen : ∀ k ≤ L, IsOpenSubspace (V k) (V k) := by
    intro k hk'
    rcases k with _ | k
    · obtain ⟨W, -, hVW⟩ := hw0.1; exact ⟨subset_rfl, hVW.2⟩
    · exact ⟨subset_rfl, (hT k (by omega)).2.1.2⟩
  have hinv : ∀ k ≤ L, F.G.IsCoveredByHomogeneousCharts (V k) := by
    intro k hk'
    rcases k with _ | k
    · exact hw0.2.2.1
    · exact (hT k (by omega)).2.2.1
  have hvar : ∀ k ≤ i, IsNormalVariety (V k) := by
    intro k
    induction k with
    | zero => intro h0; obtain ⟨R, hR, -⟩ := hPc 0 h0; exact WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 ⟨R, hR⟩
    | succ k ih =>
      intro hk'
      have hVk := ih (by omega)
      have hts := hT k (by omega)
      have hn := hN K jF F (V k) (I k) hVk (hinv k (by omega)) hts.1.1 hts.1.2.1
      obtain ⟨R, hR, -⟩ := hPc (k + 1) hk'
      exact hV.openVar K (V (k + 1)) (normalizedBlowup (V k) (I k)) hn.1 hts.2.1 ⟨R, hR⟩
  have hV0 := hvar 0 (Nat.zero_le _)
  have hVi := hvar i le_rfl
  have hg : IsCoherentIdeal (V 0) (pullback F.X If) := (hI.pull_idl F.var (hopen 0 (Nat.zero_le _)) (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) hIf).1
  have hIg : IsCoherentIdeal (V i) (pullback (V 0) (pullback F.X If)) := (hI.pull_idl hV0 (hopen i hi) (hov i hi) hg).1
  have hmeas : ∀ Q : UntiltPoint Vp Λ K t, (∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) (pullback F.X If)) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q :=
    fun Q hc => WindowHypotheses.untiltIdealNorm_pullback hP hV0 hVi (hov i hi) hg Q hc
  have ha1 : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q ≤ 1 := fun Q => TowerLevelBound.untiltIdealNorm_le_one hP hV0 hg Q
  have hsubI : ∀ R ∈ V i, pullback (V 0) (pullback F.X If) R ⊆ R := fun R hR => (hI.at_pt (hopen i hi) hIg hR).1
  set S := {x : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P r true / r}
    with hSdef
  have hSne : S.Nonempty := ⟨_, 1, one_pos, le_rfl, rfl⟩
  have hS0 : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨r, hr0, -, rfl⟩; exact div_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.supIdealNormOnBall_nonneg F) hr0.le
  have hSbdd : BddBelow S := ⟨0, hS0⟩
  refine ⟨sInf S, le_csInf hSne hS0, ⟨hP0, fun r hr0 hr1 => ?_⟩, fun ρ hρ0 hρ1 => ?_⟩
  · have h1 := csInf_le hSbdd ⟨r, hr0, hr1, rfl⟩
    calc sInf S * r ≤ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P r true / r) * r :=
          mul_le_mul_of_nonneg_right h1 hr0.le
      _ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P r true := div_mul_cancel₀ _ hr0.ne'
  · have hM0 : 0 ≤ max (sInf S * ρ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P 1 true * ρ ^ 2) :=
      le_max_of_le_right (mul_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameOrderReduction.supIdealNormOnBall_nonneg F) (sq_nonneg _))
    apply Real.sSup_le _ hM0
    rintro x ⟨Q, hQ, rfl⟩
    obtain ⟨c, jj, jQ, τ, τQ, hL, hLQ, hNr, hdV⟩ := hQ
    simp only [Bool.false_eq_true, if_false] at hdV
    have hdVr : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jj jQ : ℝ) ≤ ρ := by
      have h := NNReal.coe_le_coe.2 hdV
      rwa [Real.coe_toNNReal _ hρ0.le] at h
    have hdP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj τ hL.2.1
    have hdQ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jQ τQ hLQ.2.1
    obtain ⟨J', hGG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S c.C jj).1
    obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries Vp c.C jj τ J' hL.2.1 hGG
    obtain ⟨G, -, hGA, -, hG⟩ := hIg c.A c.chart c.sub
    set R := localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj)) with hRdef
    have hRA : R ∈ spec c.A := ⟨_, inferInstance, rfl⟩
    have hRV : R ∈ V i := c.sub hRA
    have hcQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R := by
      have h' := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hLQ hdQ
      rwa [← openUnitBallIdeal_eq_of_hasSameCenter hCy c (hasSameCenter_of_near hNr hdQ) hdP hdQ] at h'
    have hgen : ∀ a : c.A, (a : K) ∈ G → ∀ (Q' : UntiltPoint Vp Λ K t) jQ' τQ',
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q' jQ' τQ' → Q'.seminorm (a : K) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q' := by
      intro a ha Q' jQ' τQ' hLQ'
      have hdQ' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jQ' τQ' hLQ'.2.1
      have hc' := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hLQ' hdQ'
      have hR'A : localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdQ' c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jQ')) ∈ spec c.A :=
        ⟨_, inferInstance, rfl⟩
      rw [← hmeas Q' ⟨_, c.sub hR'A, hc'⟩]
      refine le_csSup ⟨1, ?_⟩ ⟨_, c.sub hR'A, hc', _, ?_, rfl⟩
      · rintro y ⟨R', hR', hc'', f, hf, rfl⟩; exact (hc''.2 f (hsubI R' hR' hf)).1
      · rw [hG _ hR'A]; exact Submodule.subset_span ha
    have hgenQ : ∀ x ∈ G, Q.seminorm x ≤
        max (sInf S * ρ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P 1 true * ρ ^ 2) := by
      intro x hx
      obtain ⟨sx, hsx⟩ := exists_toQuotient_eq_mk c ⟨x, hGA hx⟩
      have hPv : P.seminorm x = 0 :=
        le_antisymm ((hgen ⟨x, hGA hx⟩ hx P jj τ hL).trans hP0.le) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P _)
      have hPv' := hPv
      rw [show x = ((⟨x, hGA hx⟩ : c.A) : K) from rfl, seminorm_eq_of_isChartLift hCy hL ⟨x, hGA hx⟩ sx hsx] at hPv'
      obtain ⟨a, ha⟩ := SchwarzLemma.exists_eq_mul_definingEquation_of_untiltNorm_eq_zero hdP (by exact_mod_cast hPv')
      have hup := SchwarzLemma.seminorm_le_max_linearPartNorm_of_chartDistance_le F hCy hAC ha1 hL hGG hsx (hgen ⟨x, hGA hx⟩ hx) ha hΦ hLQ hNr hdVr hρ1
      have hell : (linearPartNorm Vp (MvPowerSeries.constantCoeff (J' (c.C.definingEquation p)))
          (J' sx - algebraMap (WittVector p O) _ a * J' (c.C.definingEquation p)) : ℝ) ≤ sInf S := by
        refine le_csInf hSne ?_
        rintro y ⟨r, hr0, hr1, rfl⟩
        rw [le_div_iff₀ hr0]
        exact SchwarzLemma.linearPartNorm_mul_le_supIdealNormOnBall F hCy ha1 hL hGG hsx (hgen ⟨x, hGA hx⟩ hx) ha hΦ hr0 hr1
      exact hup.trans (max_le_max (mul_le_mul_of_nonneg_right hell hρ0.le) le_rfl)
    rw [← hmeas Q ⟨R, hRV, hcQ⟩]
    apply Real.sSup_le _ hM0
    rintro y ⟨R', hR', hc', f, hf, rfl⟩
    have hR'e : R' = R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.isCenter_unique hCy hVi Q hR' hRV hc' hcQ
    rw [hR'e, hG _ hRA] at hf
    have hGQ : G ⊆ Q.R := fun x hx => hcQ.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (hGA hx))
    exact (seminorm_le_of_mem_spanIn hCy Q hcQ hGQ hM0 hgenQ f hf).2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
