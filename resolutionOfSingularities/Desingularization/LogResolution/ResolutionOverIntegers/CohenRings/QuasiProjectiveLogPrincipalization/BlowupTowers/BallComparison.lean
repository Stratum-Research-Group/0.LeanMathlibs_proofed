import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogChartRadiusShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SeparatedBallShrinking
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
  [PerfectRing O p] {m : ℕ} {t : Fin m → Λ} {j : ℕ}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition in
theorem blowupBallSubsetBallBelowOne_of_existsLogLiftChartPair (Vp : PerfectCompleteValuation p O) (F : EquivariantBoundaryVariety Λ K j) (hL : ExistsLogLiftChartPair Vp t F) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) :
    BlowupBallSubsetBallBelowOne Vp t F := by
  intro hAC hCy V V' I hM hS hI hO hS' P hP Q r b hr hb hQ
  obtain ⟨c', j', _, τ', _, hChartLiftP, -⟩ := id hQ
  obtain ⟨c, c'', L, jP, τP, hAle, hσ, hLP''⟩ := hL hAC hCy V V' I hM hS hI hO hS' P hP c' j' τ' hChartLiftP
  obtain ⟨jQ, τQ, hLQ'', hSameCenter, hd⟩ :=
    hB K K p O Vp hAC hCy (frameBoundaryIdeal F) V' (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizedBlowupSeparated.isSeparatedSpace_of_isOpenSubspace_normalizedBlowup hM hO) (AlgHom.id Λ K) c'' P Q jP τP r b hLP'' hr hb hQ
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c''.C jP jQ < 1 := by
    cases b with
    | false => exact lt_of_le_of_lt (by simpa using hd) (hb rfl)
    | true => exact lt_of_lt_of_le (by simpa using hd) hr
  obtain ⟨hSCc, hdc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftContractsDistance Vp c.n c''.n c.S c''.S hAC c.C c''.C L jP jQ τP τQ
    hLP''.2.1 hLQ''.2.1 hSameCenter hd1
  obtain ⟨τ1, h1⟩ := isLiftOf_comp_logLift c c'' L hAle hσ hLP''
  obtain ⟨τ2, h2⟩ := isLiftOf_comp_logLift c c'' L hAle hσ hLQ''
  refine ⟨c, jP.comp L.Φ, jQ.comp L.Φ, τ1, τ2, h1, h2, hSCc, ?_⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact le_trans hdc hd
  | true => simp only [↓reduceIte] at hd ⊢; exact lt_of_le_of_lt hdc hd

theorem ballComparisonForStableModel_of_inUnitBallOfConstNormOnBall {Vp : PerfectCompleteValuation p O} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (eqv : PointSpace Λ K → Prop)
    (hA : InUnitBallOfConstNormOnBall Vp t F) (hL : ExistsLogLiftChartPair Vp t F) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : StablePrincipalization.BallComparisonForStableModel F om eqv :=
  radiusShrinks_of_distanceShrinks F om eqv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hA (blowupBallSubsetBallBelowOne_of_existsLogLiftChartPair Vp F hL hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
