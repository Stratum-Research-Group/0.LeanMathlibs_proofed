import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftContraction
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace LogLiftComposition
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.isCenter_of_dominates (P : UntiltPoint Vp Λ K t) {R R' : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') (hD : Dominates R' R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  refine ⟨le_trans hD.1 hc.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 f (hD.1 hf)
  refine ⟨h1, h2.trans ⟨fun hn hu => hn ⟨hD.1 hf, hu.2.1, hD.1 hu.2.2⟩, fun hn hu => ?_⟩⟩
  exact (hD.2 ⟨hf, hn⟩).2 hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.mem_untiltPoints_of_isOpenIn_normalizedBlowup {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V V' : PointSpace Λ K} {I : IdealSheaf Λ K}
    (hO : IsOpenSubspace V' (normalizedBlowup V I)) {P : UntiltPoint Vp Λ K t} (hP : P ∈ boundaryPoints (Vp := Vp) F V') : P ∈ boundaryPoints (Vp := Vp) F V := by
  obtain ⟨⟨hR, h1, ⟨R', hR', hc⟩, hlt⟩, hlt'⟩ := hP
  obtain ⟨R, hRV, -, -, -, -, -, -, hD⟩ := hO.1 hR'
  exact ⟨⟨hR, h1, ⟨R, hRV, isCenter_of_dominates P hc hD⟩, hlt⟩, hlt'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.untiltIdealNorm_le_one {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V : PointSpace Λ K} {T : IdealSheaf Λ K} (hT : IsInvertibleMonomialIdeal F V T)
    (P : UntiltPoint Vp Λ K t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro x ⟨R, hR, hc, f, hf, rfl⟩
  obtain ⟨k, hk, hTR⟩ := hT.2.2 R hR
  rw [hTR] at hf
  exact (hc.2 f (spanIn_singleton_subset hk.1 hf)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.isLiftOf_comp_logLift {π : IdealSheaf Λ K} {U U' : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C) (hle : c.A ≤ c''.A)
    (hσ : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι (Subalgebra.inclusion hle a))
    {P : UntiltPoint Vp Λ K t} {j : c''.S →+* WittVector p O} {τ : Fin c''.n → O}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c'' (AlgHom.id Λ K) P j τ) : ∃ τ', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P (j.comp L.Φ) τ' := by
  obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c''.n c''.S c''.C j).1
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C (j.comp L.Φ)).1
  obtain ⟨⟨τ', hτ', -⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial Vp c.n c''.n c.S c''.S c.C c''.C L j τ J' J h.2.1 hJ' hJ
  refine ⟨τ', fun a ha => h.1 a (hle ha), hτ', fun a s hs => ?_⟩
  obtain ⟨hm, he⟩ := h.2.2 (Subalgebra.inclusion hle a) (L.Φ s) (hσ a s hs)
  exact ⟨hm, by rw [RingHom.comp_apply]; exact he⟩

end LogLiftComposition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusShrinks_of_distanceShrinks {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (eqv : PointSpace Λ K → Prop)
    (hCy : UntiltFieldIsValued Vp) (hA : InUnitBallOfConstNormOnBall Vp t F) (hD : BlowupBallSubsetBallBelowOne Vp t F) : BallComparisonForStableModel F om eqv := by
  intro hAC V V' T I r₀ hW hTS hO _hInv hSnc P hP
  refine ⟨fun Q hQ => ?_, fun Q r b hr hb hQ => hD hAC hCy V V' I hW.1 hW.2.1 hTS.1 hO hSnc P hP Q r b hr hb hQ⟩
  have hPV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.mem_untiltPoints_of_isOpenIn_normalizedBlowup F hO hP
  have hρ : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.untiltIdealNorm_le_one F hW.2.2.2.2.2.1 P
  exact hA hAC hCy V V' I hW.1 hW.2.1 hTS.1 hTS.2.2.1 hO hSnc P hP _ hρ
    (fun Q' hQ' hQ'Z => hTS.2.2.2 P hPV Q' ⟨Or.inr hQ', hQ'Z⟩) Q hQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
