import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormBoundHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedBallNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OpenUnitBallIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter NNReal

universe u

namespace ClosedBallNormBound

theorem of_chartClosed_of_forall (k : Type u) [CommRing k]
    (hCC : ∀ {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
      NormBoundOfOpenBallBound V)
    (hU : ∀ (K : Type u) [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
      [PerfectRing O p] {m : ℕ} (t : Fin m → k) (Vp : PerfectCompleteValuation p O), IdealNormLeOfChartBound k K t Vp)
    (hD : ∀ (K : Type u) [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
      [PerfectRing O p] {m : ℕ} (t : Fin m → k) (Vp : PerfectCompleteValuation p O), NormLeIdealNormOfMemChart k K t Vp)
    (hT : ∀ (K : Type u) [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
      [PerfectRing O p] {m : ℕ} (t : Fin m → k) (Vp : PerfectCompleteValuation p O), BoundaryNormPosLtOne k K t Vp) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.NormLeOnClosedBallOfOpenBall k := by
  intro K _ _ p _ O _ _ _ Vp m t j F eqv V T r₀ hAC hW J₁ hJ₁ _hInv _hCo P _hP hopen Q hQ
  obtain ⟨⟨W, hWm, hVW⟩, -⟩ := id hW
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have huniq : ∀ X : UntiltPoint Vp k K t, ∀ R ∈ V, ∀ R' ∈ V,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R' → R = R' :=
    fun X R hR R' hR' c c' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hCy
      (fun R₁ h₁ R₂ h₂ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated k K j F W hWm R₁ (hVW.1 h₁) R₂ (hVW.1 h₂))
      X hR hR' c c'
  have hcov : ∀ R ∈ V, ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V :=
    hVW.2
  obtain ⟨c, jP, jQ, τ, τ', hPl, hQl, hsc, hd⟩ := hQ
  simp only [Bool.false_eq_true, if_false] at hd
  obtain ⟨hr0, hr1⟩ := hT K t Vp F eqv V T r₀ c P jP τ (huniq P) hW hPl
  have hr0' : (0 : ℝ≥0) < (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P).toNNReal := Real.toNNReal_pos.2 hr0
  have hr1' : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P).toNNReal < 1 := Real.toNNReal_lt_one.2 hr1
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C jP).1
  have hB0 : (0 : ℝ) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J₁ P := Real.sSup_nonneg (by
    rintro x ⟨R, -, -, f, -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P f)
  refine hU K t Vp (pullback F.X F.π) V J₁ c Q jQ τ' (huniq Q) hJ₁ hQl _ hB0 ?_
  intro a s hs ha
  have key := hCC Vp hAC c.C jP jQ τ τ' J s _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J₁ P).toNNReal
    hPl.2.1 hQl.2.1 hJ hsc hd hr0' hr1' ?_
  · exact (Real.le_toNNReal_iff_coe_le hB0).1 key
  intro ε ψ hψ hrad
  have hL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C jP τ J ε ψ hPl.2.1 hJ hψ
  have hDist : IsDistinguished Vp ((ψ.toRingHom.comp J) (c.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C _ τ hL.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.ballPointIsNear Vp c.n c.S c.C jP J ε ψ hJ hψ
  obtain ⟨Q₂, -, hQ₂, -⟩ :=
    exists_untiltPoint_isChartLift_of_lift (t := t) hCy c hL.1 hDist (untiltFieldNorm_residueOfChart_lt_one_of_hasSameCenter hCy hPl (hasSameCenter_of_near hN hDist) hDist)
  have hin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q₂
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P).toNNReal true := by
    refine ⟨c, jP, ψ.toRingHom.comp J, τ, τ, hPl, hQ₂, hN, ?_⟩
    simp only [if_true, hL.2]
    exact hrad
  rw [Real.le_toNNReal_iff_coe_le hB0]
  exact (hD K t Vp (pullback F.X F.π) V J₁ c Q₂ _ τ hcov hJ₁ hQ₂ a s hs ha).trans (hopen Q₂ hin)

end ClosedBallNormBound

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
