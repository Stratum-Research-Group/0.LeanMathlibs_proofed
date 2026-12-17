import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal

universe u

namespace NearChain

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.NearChain.isNear_and_chartDistance_le_of_chain (Vp : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots Vp) {n : ℕ} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {jq j'' jb M : S →+* WittVector p O} {τq τ'' τb τM : Fin n → O} {r : ℝ≥0} (hr : r < 1)
    (hLq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jq τq) (hL'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j'' τ'') (hLb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jb τb) (hLM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C M τM)
    (hA1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C j'' jq) (hA2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C j'' jq ≤ r)
    (hB1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C jb j'') (hB2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C jb j'' ≤ r)
    (hC1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C jb M) (hC2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C jb M ≤ r) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C jq M ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C jq M ≤ r := by
  have hU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap n S) hAC C
  have hChartDistLtOne : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C jb j'' < 1 := lt_of_le_of_lt hB2 hr
  have hsym := (hU jb j'' j'' τb τ'' τ'' hLb hL'' hL'' hB1 hB1 hChartDistLtOne hChartDistLtOne).1
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C j'' jb ≤ r := hsym ▸ hB2
  have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C jb jq ≤ r :=
    ((hU j'' jb jq τ'' τb τq hL'' hLb hLq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hLb hL'' hB1) hA1 (lt_of_le_of_lt h1 hr)
      (lt_of_le_of_lt hA2 hr)).2).trans (max_le h1 hA2)
  have hSq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C jb jq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_trans hB1 hA1
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hLb hLq hSq) hC1, ?_⟩
  exact ((hU jb jq M τb τq τM hLb hLq hLM hSq hC1 (lt_of_le_of_lt h2 hr) (lt_of_le_of_lt hC2 hr)).2).trans
    (max_le h2 hC2)

end NearChain

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.existsNearBaseLiftOfMovedPoint_of_baseChartBallLiftNear (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.BaseChartBallLiftNear Vp F₀) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.ExistsRestrictionLiftIff Vp t K K')
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.BaseLiftOfChartLift Vp F₀ X' V) (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqLiftMonomialNorm Vp F₀ N X' V) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.ExistsNearBaseLiftOfMovedPoint Vp F₀ N X' V := by
  intro hPr q
  obtain ⟨hN, -, -, -, hAC, hStd⟩ := hPr
  set r : ℝ≥0 := Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) ^ (N + 1) with hr_def
  have hlt1 : Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) < 1 := q.hj₁.2.1.2.2
  have hr : r < 1 := pow_lt_one₀ zero_le hlt1 (Nat.succ_ne_zero N)
  have hpi : Vp.v (∏ i, q.τ₂ i ^ q.D₂.c.C.α i) = Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) := by
    have e1 := hU hStd q.D₁.c q.P q.j₁ q.τ₁ q.hP q.hj₁
    have e2 := hU hStd q.D₂.c q.P q.j₂ q.τ₂ q.hP q.hj₂
    exact NNReal.coe_injective (e2.symm.trans e1)
  obtain ⟨Qr, hQr⟩ := hR q.Q₁
  obtain ⟨τB₁, hlB₁, -⟩ := hA q.D₁.c q.D₁.cB q.D₁.B q.D₁.hΦ q.Q₁ q.jQ₁ q.τQ₁ q.hjQ₁
  have hlr₁ := (hQr _ _ q.D₁.cB _ _).mp hlB₁
  have hball : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (AlgHom.id k K) q.Qb Qr r false :=
    ⟨q.D₁.cB, q.jb₁, q.jQ₁.comp q.D₁.B.L.Φ, q.τb, τB₁, q.hb₁, hlr₁, q.hs₁.1, by simp only [Bool.false_eq_true, if_false]; exact q.hs₁.2.1⟩
  obtain ⟨jq, τq, hlq, hscq, hdq⟩ := hBR hAC q.D₂.cB q.Qb Qr q.j'' q.τ'' r false q.hb₂ hr.le (fun _ => hr) hball
  simp only [Bool.false_eq_true, if_false] at hdq
  have hlq' := (hQr _ _ q.D₂.cB _ _).mpr hlq
  refine ⟨jq, τq, hlq', ?_⟩
  obtain ⟨τP₂, hlP₂, -⟩ := hA q.D₂.c q.D₂.cB q.D₂.B q.D₂.hΦ q.P q.j₂ q.τ₂ q.hj₂
  obtain ⟨τQ₂B, hlQ₂, -⟩ := hA q.D₂.c q.D₂.cB q.D₂.B q.D₂.hΦ q.Q₂ q.jQ₂ q.τQ₂ q.hjQ₂
  have hLb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift Vp q.D₂.cB.C N hN _ _ τP₂ q.β₂ hlP₂.2.1 q.hm₂
  have hC2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp q.D₂.cB.C q.jb₂ (q.jQ₂.comp q.D₂.B.L.Φ) ≤ r := by
    rw [hr_def, ← hpi]; exact q.hs₂.2.1
  exact NearChain.isNear_and_chartDistance_le_of_chain Vp hAC q.D₂.cB.C hr hlq.2.1 q.hb₂.2.1 hLb hlQ₂.2.1 hscq hdq q.hsc q.hdv q.hs₂.1 hC2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts
