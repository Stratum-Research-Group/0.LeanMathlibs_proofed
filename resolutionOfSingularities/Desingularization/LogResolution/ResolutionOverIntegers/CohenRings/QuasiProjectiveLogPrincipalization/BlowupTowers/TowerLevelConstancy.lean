import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CoherentNormsInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormConstancyOnUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ} {j : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.constancyPreservedByTowerLevel_of_ballComparison (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) (eqv : PointSpace Λ K → Prop)
    (h2 : StablePrincipalization.BallComparisonForStableModel F om eqv) (hSh : ExistsTubePointSameCoherentNormsInUnitBall Vp tb F eqv) (hClosedBallSubsetUnitBall : ClosedRadiusBallSubsetUnitBall Vp tb F eqv) (hTr : UnitBallTrans Vp tb F eqv)
    (hB : UnitBallEqChartBallOne Vp tb F) (hMemOwnClosedRadiusBall : MemOwnClosedRadiusBall (Vp := Vp) tb F eqv) (hInUnitBallOfConstNormOnBall : InUnitBallOfConstNormOnBall Vp tb F) : StablePrincipalization.ConstancyPreservedByTowerLevel F om eqv := by
  intro hac V V' T I₀ I J r₀ D hW _hQI hTS hW3 P hP hC0
  obtain ⟨hIst, hV'open, hV'inv, hV'snc, _hD, hJst, hJ⟩ := hTS
  have hPV : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V := BallSupNorm.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup F hV'open hP
  obtain ⟨W₀, -, hVopen⟩ := hW.1
  have hVsnc := hW.2.1
  have hsup : ∀ X ∈ boundaryPoints (Vp := Vp) (t := tb) F V, InUnitBall (frameBoundaryIdeal F) V P X →
      ballSupNorm F V T I₀ X = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ P :=
    fun X hX hPX => BallSupNorm.ballSupNorm_eq_of_untiltIdealNorm_eq_on_ball F V T I₀ X _ (hMemOwnClosedRadiusBall hac V T r₀ hW X hX)
      (fun Q hb => hC0 Q (hTr hac V T r₀ hW P hPV X hPX Q (hClosedBallSubsetUnitBall hac V T r₀ hW X hX Q hb)))
  have hInUnitBall : InUnitBall (frameBoundaryIdeal F) V P P := hClosedBallSubsetUnitBall hac V T r₀ hW P hPV P (hMemOwnClosedRadiusBall hac V T r₀ hW P hPV)
  have hi : IsConstOnUnitBall F V V J P := by
    intro Q hQ
    obtain ⟨Q₀, hQ₀, hPQ₀, heq⟩ := hSh hac V T r₀ hW P hPV Q hQ
    rw [← heq J hJst.1, hJ Q₀ hQ₀, hJ P hPV, hsup Q₀ hQ₀ hPQ₀, hsup P hPV hInUnitBall]
  have hI : IsConstOnUnitBall F V V I P := hW3 P hPV hi
  have hiff : ∀ Q, InUnitBall (frameBoundaryIdeal F) V' P Q ↔ InUnitBall (frameBoundaryIdeal F) V P Q := by
    intro Q
    constructor
    · intro h'
      have hb' := (hB hac V' (normalizedBlowup V I) hV'open hV'snc P hP Q).1 h'
      have hb := (h2 hac V V' T I r₀ hW hIst hV'open hV'inv hV'snc P hP).2 Q 1 true le_rfl
        (fun h => absurd h (by decide)) hb'
      exact (hB hac V W₀ hVopen hVsnc P hPV Q).2 hb
    · intro h
      exact hInUnitBallOfConstNormOnBall hac (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) V V' I hW.1 hVsnc hIst.1 hIst.2.2.1 hV'open hV'snc P hP 1 le_rfl
        (fun Q hb _ => hI Q ((hB hac V W₀ hVopen hVsnc P hPV Q).2 hb)) Q
        ((hB hac V W₀ hVopen hVsnc P hPV Q).1 h)
  exact ⟨hi, hiff, fun Q hQ => hC0 Q ((hiff Q).1 hQ)⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
