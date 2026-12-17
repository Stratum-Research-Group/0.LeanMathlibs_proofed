import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
  [CharP O p] [PerfectRing O p] {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.exists_isChartLift_near_firstMovedPointLift (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K')
    (hPr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.MovedPointsHypotheses Vp F₀ N X' V)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.BaseLiftOfChartLift Vp F₀ X' V) (hPi : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqOfSimilarToMove Vp)
    (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqLiftMonomialNorm Vp F₀ N X' V)
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.TubeSubsetSpaceTube Vp F₀ N X' V)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.ExistsNearBaseLiftOfMovedPoint Vp F₀ N X' V)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.VarTiltsDifferByOneUnit Vp F₀ N X' V)
    (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.MoveHasLiftOnChart Vp F₀ N X' V)
    (hH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IsSimilarOfMovedLift Vp F₀ N X' V)
    (q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.MovedPointsData Vp F₀ N X' V) :
    ∃ (j' : q.D₁.c.S →+* WittVector p O) (τ' : Fin q.D₁.c.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift q.D₁.c (AlgHom.id k K') q.Q₂ j' τ' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp q.D₁.c.C q.jQ₁ j' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp q.D₁.c.C q.jQ₁ j' ≤ Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) := by
  have hPr' := hPr
  obtain ⟨hN, -, -, -, hAC, hStd⟩ := hPr
  have hDQ₁ : IsDistinguished Vp (q.jQ₁ (q.D₁.c.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ _ _ q.hjQ₁.2.1
  have hpi : Vp.v (∏ i, q.τQ₁ i ^ q.D₁.c.C.α i) = Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) :=
    hPi hAC q.D₁.c.C q.D₁.cB.C q.D₁.B.L N q.j₁ q.jQ₁ q.τ₁ q.τQ₁ q.β₁ q.jb₁ _ _ hN q.hj₁.2.1
      q.hjQ₁.2.1 q.hm₁ q.hd₁
      hDQ₁ q.hs₁
  have hL := q.hj₁.2.1
  have hpos : 0 < Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) :=
    pos_iff_ne_zero.mpr fun h => hL.2.1 (Vp.eq_zero _ h)
  have hlt1 : Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) < 1 := hL.2.2
  have hMove : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' q.Q₁ q.Q₂ true := by
    obtain ⟨jq, τq, hlq, hscq, hdq⟩ := hC hPr' q
    obtain ⟨τB, hlB, -⟩ := hA q.D₂.c q.D₂.cB q.D₂.B q.D₂.hΦ q.Q₂ q.jQ₂ q.τQ₂ q.hjQ₂
    refine ⟨hT hStd _ q.hQ₁, hT hStd _ q.hQ₂, ?_, fun a => hE hPr' q a⟩
    refine ⟨q.D₂.cB, jq, q.jQ₂.comp q.D₂.B.L.Φ, τq, τB, hlq, hlB, hscq, ?_⟩
    have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π q.Q₁ =
        (Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) : ℝ) := by
      rw [hU hStd q.D₁.c q.Q₁ q.jQ₁ q.τQ₁ q.hQ₁ q.hjQ₁, hpi]
    simp only [if_true]
    rw [hu, ← NNReal.coe_pow, Real.toNNReal_coe]
    exact lt_of_le_of_lt hdq (pow_lt_pow_right_of_lt_one₀ hpos hlt1 (Nat.lt_succ_self N))
  obtain ⟨j', τ', hj'⟩ :=
    hF hAC hStd q.D₁.c q.Q₁ q.Q₂ q.jQ₁ q.τQ₁ q.hQ₁ q.hQ₂ q.hjQ₁ hMove
  have hS := hH hPr' q j' τ' hj'
  have hD' : IsDistinguished Vp (j' (q.D₁.c.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ _ _ hj'.2.1
  obtain ⟨hsc, hdv⟩ := q.D₁.rigid hAC q.jQ₁ j' q.τQ₁ τ' q.hjQ₁.2.1 hj'.2.1 hDQ₁ hD' hS
  exact ⟨j', τ', hj', hsc, hpi ▸ hdv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.isSimilarOfMovedLift_of_nearBase_of_varNormClose (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K')
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.NearBaseOfMovedLift Vp F₀ N X' V)
    (hV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.VarNormCloseOfMovedLift Vp F₀ N X' V) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IsSimilarOfMovedLift Vp F₀ N X' V := fun hPr q j' τ' hj' =>
  ⟨(hB hPr q j' τ' hj').1, (hB hPr q j' τ' hj').2, hV hPr q j' τ' hj'⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.existsCloseLiftOfSimilarMoves_of_forall_hypotheses (k : Type u) [CommRing k]
    (hPieces : ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
      [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ)
      [Fact p.Prime] {mt : ℕ} (t : Fin mt → k)
      (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ)
      {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O]
      [CharP O p] [PerfectRing O p]
      (Vp : PerfectCompleteValuation p O) , Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.MovedPointsHypotheses Vp F₀ N X' V →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.BaseLiftOfChartLift Vp F₀ X' V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqOfSimilarToMove Vp ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqLiftMonomialNorm Vp F₀ N X' V ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.TubeSubsetSpaceTube Vp F₀ N X' V ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.ExistsNearBaseLiftOfMovedPoint Vp F₀ N X' V ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.VarTiltsDifferByOneUnit Vp F₀ N X' V ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.MoveHasLiftOnChart Vp F₀ N X' V ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IsSimilarOfMovedLift Vp F₀ N X' V) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.ExistsCloseLiftOfSimilarMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN hp hB hk hAC hStd
    r₁ r₂ R₁ R₂ D₁ D₂ P Q₁ Q₂ j₁ jQ₁ τ₁ τQ₁
    j₂ jQ₂ τ₂ τQ₂ β₁ β₂ jb₁ jb₂ j'' Qb τb τ'' hP hQ₁ hQ₂ hj₁ hj₂ hjQ₁ hjQ₂ hm₁ hm₂ hd₁ hd₂
    hs₁ hs₂ hb₁ hb₂ hsc hdv
  have hPr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.MovedPointsHypotheses Vp F₀ N X' V :=
    ⟨hN, hp, hB, ⟨κ, inferInstance, red, hk⟩, hAC, hStd⟩
  obtain ⟨hA, hPi, hU, hT, hC, hE, hF, hH⟩ := hPieces K K' p t F₀ N X' V O Vp hPr
  exact exists_isChartLift_near_firstMovedPointLift Vp F₀ N X' V hPr hA hPi hU hT hC hE hF hH
    { r₁ := r₁, r₂ := r₂, R₁ := R₁, R₂ := R₂, D₁ := D₁, D₂ := D₂, P := P, Q₁ := Q₁, Q₂ := Q₂,
      j₁ := j₁, jQ₁ := jQ₁,
      τ₁ := τ₁, τQ₁ := τQ₁, j₂ := j₂, jQ₂ := jQ₂, τ₂ := τ₂, τQ₂ := τQ₂, β₁ := β₁, β₂ := β₂,
      jb₁ := jb₁, jb₂ := jb₂,
      j'' := j'', Qb := Qb, τb := τb, τ'' := τ'', hP := hP, hQ₁ := hQ₁, hQ₂ := hQ₂, hj₁ := hj₁,
      hj₂ := hj₂,
      hjQ₁ := hjQ₁, hjQ₂ := hjQ₂, hm₁ := hm₁, hm₂ := hm₂, hd₁ := hd₁, hd₂ := hd₂, hs₁ := hs₁,
      hs₂ := hs₂, hb₁ := hb₁,
      hb₂ := hb₂, hsc := hsc, hdv := hdv }

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts
