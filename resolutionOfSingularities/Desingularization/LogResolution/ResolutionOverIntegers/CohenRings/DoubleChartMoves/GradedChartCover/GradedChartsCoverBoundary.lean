import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartQuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.MonomialVariables
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.BaseChartAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.LogCoordsSnc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.WeightZeroCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradingCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.NaturalPolydiscHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedLogLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.DomainShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedNaturalPolydiscAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.LiftFractionOfValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.LiftMemValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.FractionWithBoundaryDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.NaturalChartRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartFamilyOfMonoRigid
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions (VarsAreMonomial)

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem gradedChartsCoverBoundary_of_chartAxioms (hBase : ChartAxioms Λ) (hVM : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.VarsAreMonomialOfModel Λ) (hGr : ExistsGradedChartAt Λ p κ red s t φ)
    (hBC : ExistsBaseChartAtPoint Λ p κ red s t φ) (hCM : LogCoordsAreSncAt Λ p κ red s t φ) (hGL : ExistsGradedLogLiftAt Λ p κ red s t φ)
    (hDS : ExistsDomainShrinking Λ p κ red s t φ) : GradedChartsCoverBoundary Λ p κ red s t φ := by
  classical
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp _hN hB hStd R hRV h1
  obtain ⟨hsnc, hinv, -, W, hWm, hVW⟩ := hStd
  have hRW : R ∈ W := hVW.1 hRV
  let F' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K' l p t :=
    { toEquivariantBoundaryVariety := X'.F, pe := X'.pEq.trans F₀.pe, algebraMap_mem_boundaryIdeal := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hBase F₀.algebraMap_mem_boundaryIdeal X',
      pinv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hBase F₀.pinv X' }
  have hvm : VarsAreMonomial F₀.toEquivariantBoundaryVariety X' V := hVM K K' F₀.toEquivariantBoundaryVariety X' V W hWm hVW.1
  obtain ⟨cB, hA, hπ, hxs⟩ := hBC hW K K' F₀ N X' W R hB hWm hRW h1
  obtain ⟨s₀, hs⟩ := cB.chart.1
  have hT : ∀ f ∈ s₀.image (algebraMap K K') ∪ Finset.univ.image X'.v, f ∈ R ∧ ∃ l', f ∈ X'.F.G.pc l' := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      refine ⟨hA g ?_, 0, X'.deg0 g⟩
      rw [← hs]; exact Algebra.subset_adjoin hg
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨(hvm R hRV h1 a).1, _, X'.degv a⟩
  obtain ⟨D, hD⟩ := hGr hW K' l F' W V R hWm hVW hinv hRV (hsnc R hRV) h1 _ hT
  have hAD : ∀ a ∈ cB.A, algebraMap K K' a ∈ D.c.A := by
    have hle : cB.A ≤ D.c.A.comap (IsScalarTower.toAlgHom Λ K K') := by
      rw [← hs, Algebra.adjoin_le_iff]
      intro g hg
      exact hD _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
    intro a ha
    exact hle ha
  obtain ⟨hmono, huniq⟩ := hCM hW K' l F' V R D (hsnc R hRV) h1
  obtain ⟨L⟩ := hGL hW K K' F₀ X' V R D cB (hsnc R hRV) h1 hAD hπ
    (fun i hi => hmono _ (hxs i hi)) (fun b => hmono _ (hvm R hRV h1 b)) huniq
  exact hDS hW K K' F₀ X' V R (hsnc R hRV) h1 L

theorem gradedChartsCoverBoundary (hH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ) : GradedChartsCoverBoundary Λ p κ red s t φ := fun hB =>
  haveI := hB.noeth
  gradedChartsCoverBoundary_of_chartAxioms Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.varsAreMonomialOfModel Λ) (existsGradedChartAt Λ p κ red s t φ hH)
    (existsBaseChartAtPoint_of_existsStrictChart Λ p κ red s t φ (CompletedCoordinateChart.existsStrictChartWithDimension Λ)) (logCoordsAreSncAt Λ p κ red s t φ (FlatnessAndRegularity.kunzRegularity p))
    (existsGradedLogLiftAt Λ p κ red s t φ) (ChartDomainShrinking.existsDomainShrinking_of_kunzRegularity Λ p κ red s t φ (FlatnessAndRegularity.kunzRegularity p)) hB

set_option maxHeartbeats 800000 in
theorem naturalChartsCover_of_frobeniusLiftBase (hH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (hN : 1 ≤ N) (hOK : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N)) (hAC : MonicPolynomialsHaveRoots Vp)
    (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks Vp κ) (hStd : StandingHypotheses p F₀ X' V Vp N) : NaturalChartsCoverBoundaryWithWeightZero p F₀ N X' V := by
  intro R hR h1
  haveI := hB.noeth
  obtain ⟨D₀⟩ := gradedChartsCoverBoundary Λ p κ red s t φ hH hB K K' F₀ N X' V O Vp hN hOK hStd R hR h1
  obtain ⟨D, hv⟩ := exists_var_mem_homogeneous_single D₀
  obtain ⟨S₁, _, G₀, 𝒢₁, hι, hb, hψ, hF⟩ := existsGradedNaturalPolydiscAlgebra Λ p κ red s t φ hB K K' F₀ N X' V R D hN
  have hO := isDomain_quotient_naturalEquation G₀ hN D.domx (span_insert_coord_ne_top D)
  have hdom : IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by rw [map_one]; exact one_ne_zero))
  have hg : ZeroSection.zeroSectionModMonomial G₀ 1 = 1 := map_one _
  obtain ⟨T, hT1, hT2⟩ := existsLiftToFractionField Λ p κ red s t φ hB K K' F₀ N X' V R D.toGradedChartAtPoint hN S₁ G₀ 1 hg hdom
  have hV := liftMemValuationAndCoordinateValuationEqOfFaithful Λ p κ red s t φ (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB))
  have hZR := zeroSectionRegularOfChartRegular_of_kunzRegularity.{u} fun p _ => FlatnessAndRegularity.kunzRegularity p
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity.chartEquationNeZeroAndQuotientRegular_of_kunzRegularity Λ p κ red s t φ (FlatnessAndRegularity.kunzRegularity p)
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsFractionWithBoundaryDenominator Λ p κ red s t φ
  have hZ := liftIsFractionAtZeroSectionOfFaithful_of_liftMemValuation Λ p κ red s t φ hV hZR hC hB K K' F₀ N X' V O Vp hN hOK hAC hBoundedSeminormsArePullbacks hStd hD R D.toGradedChartAtPoint h1 S₁ G₀ 1 hg
    hdom T hT1 hT2
  have hU := liftCoordinateIsUnitRatioOfFaithful_of_liftMemValuation Λ p κ red s t φ hV hZR hC hB K K' F₀ N X' V O Vp hN hOK hAC hBoundedSeminormsArePullbacks hStd hD R D.toGradedChartAtPoint h1 S₁ G₀ 1 hg
    T hT1 hT2
  have hne : ∀ i ∈ D.c.C.xs, toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)) ≠ 0 := fun i hi h0 =>
    (hU i hi).1 (IsFractionRing.to_map_eq_zero_iff.1 h0)
  have hA : ∀ h ∈ D.c.A, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime],
      ∃ w z : S₁, ZeroSection.zeroSectionModMonomial G₀ w ∉ u ∧ T h * toFractionRingAway G₀ 1 w = toFractionRingAway G₀ 1 z := fun h hh u _ => by
    obtain ⟨x, y, hy, hxy⟩ := hZ h hh u
    obtain ⟨w, z, h1, h2, -⟩ := exists_mul_toFractionRingAway_eq_of_mul_eq hg _ x y hxy
    exact ⟨w, z, h2 ▸ hy, h1⟩
  have hRU : ∀ i ∈ D.c.C.xs, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime], ∃ w z : S₁,
      ZeroSection.zeroSectionModMonomial G₀ w ∉ u ∧ ZeroSection.zeroSectionModMonomial G₀ z = ZeroSection.zeroSectionModMonomial G₀ w ∧
        T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹ * toFractionRingAway G₀ 1 w = toFractionRingAway G₀ 1 z := fun i hi u _ => by
    obtain ⟨x, y, hy, -, hxy, h⟩ := (hU i hi).2 u
    obtain ⟨w, z, h1, h2, h3⟩ := exists_mul_toFractionRingAway_eq_of_mul_eq hg (T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹) x y (by
      rw [mul_right_comm, h, ← toFractionRingAway_apply, mul_right_comm, mul_inv_cancel₀ (hne i hi), one_mul])
    exact ⟨w, z, h2 ▸ hy, by rw [h2, h3, hxy], h1⟩
  have hPullbackRegularity : PullbackRegularity D G₀ T := PullbackRegularity.mk hT1 hT2 hA hne hRU
  obtain ⟨D', hD', h0⟩ := exists_naturalChartAtPoint D G₀ 𝒢₁ T hN hPullbackRegularity hv hι hb hψ hF
  refine ⟨D', ?_, ?_, h0⟩
  · have : ∀ E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R, E = D.toGradedChartAtPoint → IsMonomialBaseLift E.B := by rintro _ rfl; exact D.mono
    exact this _ hD'
  · have : ∀ E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R, E = D.toGradedChartAtPoint → ∀ i ∈ E.c.C.xs, ((E.c.xA i : E.c.A) : K') ∈ nonUnitsIn R := by
      rintro _ rfl; exact D.xsR
    exact this _ hD'

theorem naturalChartsCoverOfStandardHyp (hH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ) : NaturalChartsCoverOfStandardHyp Λ p κ red s t φ :=
  fun hB K K' _ _ _ _ _ _ _ _ F₀ N _ X' V O _ _ _ Vp h =>
    naturalChartsCover_of_frobeniusLiftBase Λ p κ red s t φ hH hB K K' F₀ N X' V O Vp h.1 h.2.2.2.1 h.2.1 h.2.2.2.2.1 h.2.2.1

theorem naturalCoverAndMonoRigidCover {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) [Desingularization.LogResolution.FFiniteCharPos κ]
    (hH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.NaturalCoverAndMonoRigidCover Vp Λ κ := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l F₀ N X' V hN _ hOK ⟨_, _, e, s, φ, hB⟩ hAC hBoundedSeminormsArePullbacks hStd
  exact ⟨naturalChartsCover_of_frobeniusLiftBase Λ p κ red s t φ hH hB K₀ KV F₀ N X' V O Vp hN hOK hAC hBoundedSeminormsArePullbacks hStd,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isRigidOnNaturalChartsOfMonomialBase Λ p κ red s t φ hB K₀ KV F₀ N X' V O Vp
      ⟨hN, hAC, hStd, hOK, hBoundedSeminormsArePullbacks, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
