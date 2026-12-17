import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialFactorAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SeminormLinearPartBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzBoundLtOne
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
universe u

theorem notMemCoordinateIdealAddSqOfGrowthOne (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    NotMemCoordinateIdealAddSqOfGrowthOne Λ p κ red s t φ := by
  intro K _ _ _ jF F O _ _ _ Vp hOP hAC V I J D T If r₀ M L tw hL1 P hP x hxV hcx f' hf' hP0 hgrow C hC hmem
  have hBW : FrobeniusLiftBase Λ p κ red s t φ := hOP.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hBW
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hBW
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hBW hFN
  have hNb := BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hBW hFN
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨hw0, -, -, -, hT⟩ := tw
  have hst : ∀ k < L, ∀ R ∈ V (k + 1), ∃ R₀ ∈ V k, Dominates R R₀ := by
    intro k hk' R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT k hk').2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ k ≤ L, ∃ R ∈ V k, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P L le_rfl hP.1.2.2.1
  have hinv : ∀ k ≤ L, F.G.IsCoveredByHomogeneousCharts (V k) := by
    intro k hk'
    rcases k with _ | k
    · exact hw0.2.2.1
    · exact (hT k (by omega)).2.2.1
  have hvar : ∀ k ≤ L, IsNormalVariety (V k) := by
    intro k
    induction k with
    | zero => intro h0; obtain ⟨R, hR, -⟩ := hPc 0 h0; exact WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 ⟨R, hR⟩
    | succ k ih =>
      intro hk'
      have hVk := ih (by omega)
      have hts := hT k (by omega)
      have hn := hNb K jF F (V k) (I k) hVk (hinv k (by omega)) hts.1.1 hts.1.2.1
      obtain ⟨R, hR, -⟩ := hPc (k + 1) hk'
      exact hV.openVar K (V (k + 1)) (normalizedBlowup (V k) (I k)) hn.1 hts.2.1 ⟨R, hR⟩
  have hVL := hvar L le_rfl
  have hcen : ∀ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) (V L)) (jj : c.S →+* WittVector p O) (τ : Fin c.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P jj τ → ∀ hd : IsDistinguished Vp (jj (c.C.definingEquation p)),
        localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj)) = x := fun c jj τ hL hd =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.isCenter_unique hCy hVL P (c.sub ⟨_, inferInstance, rfl⟩) hxV (isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hL hd) hcx
  have h1 := hgrow 1 one_pos le_rfl
  have hne : {y | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q
      (1 : ℝ).toNNReal true ∧ y = Q.seminorm f'}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty] at h1
    linarith
  obtain ⟨-, Q0, ⟨c0, j0, -, τ0, -, hL0, -, -, -⟩, -⟩ := hne
  have hd0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c0.n c0.S c0.C j0 τ0 hL0.2.1
  obtain ⟨J0, hGG0⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c0.n c0.S c0.C j0).1
  obtain ⟨hpiv, hπx, hgx⟩ := boundaryNormAt_eq_and_eq_spanIn_monomial hCy hL0 hGG0 hd0 (hcen c0 j0 τ0 hL0 hd0) hcx
  have hlpi : boundaryNormAt (frameBoundaryIdeal F) x P < 1 := by rw [← hpiv]; exact_mod_cast hL0.2.1.2.2
  have hπsub : frameBoundaryIdeal F x ⊆ x := by
    rw [hπx]; exact fun f hf => mem_of_mem_spanIn (Set.singleton_subset_iff.2 hgx) hf
  have hgen : ∀ g ∈ ({g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪
      {g | ∃ h ∈ nonUnitsIn x, ∃ h' ∈ nonUnitsIn x, g = h * h'}), ∃ l < 1, LinearTermLeOnLifts (frameBoundaryIdeal F) (V L) hCy x P l g := by
    rintro g (⟨a, ha, hne, rfl⟩ | ⟨h, hh, h', hh', rfl⟩)
    · exact ⟨_, max_lt (seminorm_lt_one_of_mem_nonUnitsIn hcx (prod_chartUnits_zpow_mem_nonUnitsIn C ha hne)) hlpi, linearTermLeOnLifts_of_mem_boundaryMonoid hCy hcx (prod_chartUnits_zpow_mem_boundaryMonoid C hπsub ha)⟩
    · exact ⟨_, max_lt (seminorm_lt_one_of_mem_nonUnitsIn hcx hh) (seminorm_lt_one_of_mem_nonUnitsIn hcx hh'), linearTermLeOnLifts_mul_of_mem_nonUnitsIn hCy hcx hh hh'⟩
  obtain ⟨l, hl1, hgood⟩ := linearTermLeOnLifts_of_mem_spanIn hCy hcx hgen f' hmem
  set Λs := max l (boundaryNormAt (frameBoundaryIdeal F) x P) with hΛsdef
  have hΛ1 : Λs < 1 := max_lt hl1 hlpi
  have hΛ0 : 0 ≤ Λs := (nonneg_of_linearTermLeOnLifts hgood).trans (le_max_left _ _)
  set r : ℝ := (1 + Λs) / 2 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hr1 : r < 1 := by rw [hrdef]; linarith
  have hrΛ : Λs ≤ r := by rw [hrdef]; linarith
  have h2 := hgrow r hr0 hr1.le
  have hsup : sSup {y | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q
      r.toNNReal true ∧ y = Q.seminorm f'} ≤ r * r := by
    apply Real.sSup_le _ (by positivity)
    rintro y ⟨Q, hQ, rfl⟩
    obtain ⟨c, jj, jQ, τ, τQ, hL, hLQ, hHasSameCenter, hdV⟩ := hQ
    simp only [if_true] at hdV
    have hdVr : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jj jQ : ℝ) ≤ r := by
      have h' := NNReal.coe_lt_coe.2 hdV
      rw [Real.coe_toNNReal _ hr0.le] at h'
      exact h'.le
    have hdP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj τ hL.2.1
    have hdQ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jQ τQ hLQ.2.1
    obtain ⟨J', hGG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S c.C jj).1
    obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries Vp c.C jj τ J' hL.2.1 hGG
    have hx := hcen c jj τ hL hdP
    obtain ⟨a, b, a0, b0, ra, rb, hb, ee, hla⟩ := hgood.2.2 c jj τ J' hL hGG hdP hx
    have hcQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q x := by
      have h' := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hLQ hdQ
      rwa [← openUnitBallIdeal_eq_of_hasSameCenter hCy c (hasSameCenter_of_near hHasSameCenter hdQ) hdP hdQ, hx] at h'
    have hbm : b0 ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj) := fun hm => by
      have h' := (mem_openUnitBallIdeal_iff hCy c hdP b0 b rb).1 hm
      rw [hb] at h'; exact lt_irrefl _ h'
    have hbQ : Q.seminorm (b0 : K) = 1 := by
      rw [seminorm_eq_of_isChartLift hCy hLQ b0 b rb, ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hCy hLQ),
        untiltNorm_eq_one_of_hasSameCenter hCy hLQ (hasSameCenter_of_near hHasSameCenter hdQ) hdP rb hbm]; simp
    have hQv : Q.seminorm f' = Q.seminorm (a0 : K) := by
      rw [← ee, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy Q (hcQ.1 hf') (coe_mem_support_of_isChartLift hLQ b0), hbQ, mul_one]
    have hPa : untiltNorm Vp (jj (c.C.definingEquation p)) (jj a) = 0 := by
      have h' := untiltNorm_eq_seminorm_of_mul_eq hCy hL hcx hf' ra rb hb ee
      rw [hP0] at h'; exact_mod_cast h'
    obtain ⟨a', ha'⟩ := SchwarzLemma.exists_eq_mul_definingEquation_of_untiltNorm_eq_zero hdP hPa
    have hup := seminorm_le_max_linearPartNorm_mul_of_isNear hCy hAC hL hGG ra ha' hΦ hLQ hHasSameCenter hdVr hr1
    have hπv := (boundaryNormAt_eq_and_eq_spanIn_monomial hCy hL hGG hdP hx hcx).1
    have hell : (linearPartNorm Vp (MvPowerSeries.constantCoeff (J' (c.C.definingEquation p)))
        (J' a - algebraMap (WittVector p O) _ a' * J' (c.C.definingEquation p)) : ℝ) ≤ Λs := by
      rw [hGG.1]
      have h3 := LinearPartNorm.linearPartNorm_sub_algebraMap_mul_le hdP (J' a) (J' (c.C.definingEquation p)) a'
      have h4 := linearPartNorm_distinguishedPowerSeries_le hdP (∏ i, τ i ^ c.C.α i) h
      rw [← hΦ] at h4
      have h3' : (linearPartNorm Vp (jj (c.C.definingEquation p)) (J' a - algebraMap (WittVector p O) _ a' * J' (c.C.definingEquation p)) : ℝ) ≤
          max (linearPartNorm Vp (jj (c.C.definingEquation p)) (J' a) : ℝ) (linearPartNorm Vp (jj (c.C.definingEquation p)) (J' (c.C.definingEquation p)) : ℝ) := by
        exact_mod_cast h3
      have h4' : (linearPartNorm Vp (jj (c.C.definingEquation p)) (J' (c.C.definingEquation p)) : ℝ) ≤ Vp.v (∏ i, τ i ^ c.C.α i) := by exact_mod_cast h4
      rw [hπv] at h4'
      exact h3'.trans (max_le_max hla h4')
    rw [hQv]
    refine hup.trans (max_le ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right hell hr0.le).trans (mul_le_mul_of_nonneg_right hrΛ hr0.le)
    · rw [sq]
  nlinarith

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
