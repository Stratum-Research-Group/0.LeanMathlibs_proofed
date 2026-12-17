import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace BallChartLift
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem closedBall_eq_of_mem (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) {Vp : PerfectCompleteValuation p O} (hAC : MonicPolynomialsHaveRoots Vp) {m : ℕ} {t : Fin m → Λ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (hS : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace U) {P Q : UntiltPoint Vp Λ K t} {r : NNReal} (hr : r < 1)
    (hQ : InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r false) (Q' : UntiltPoint Vp Λ K t) :
    InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q' r false ↔
      InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) Q Q' r false := by
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨c, jP, jQ, τP, τQ, hlP, hlQ, hsc, hd⟩ := hQ
  simp only [Bool.false_eq_true, if_false] at hd
  have hU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC
  have hd1 : chartDistance Vp c.C jP jQ < 1 := lt_of_le_of_lt hd hr
  constructor
  · intro h
    obtain ⟨j'', τ'', hl'', hsc'', hd''⟩ :=
      hBR K K p O Vp hAC hCy π U hS (AlgHom.id Λ K) c P Q' jP τP r false hlP hr.le (fun _ => hr) h
    simp only [Bool.false_eq_true, if_false] at hd''
    have hu := hU c.C jP jQ j'' τP τQ τ'' hlP.2.1 hlQ.2.1 hl''.2.1 hsc hsc'' hd1 (lt_of_le_of_lt hd'' hr)
    refine ⟨c, jQ, j'', τQ, τ'', hlQ, hl'',
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hlP.2.1 hlQ.2.1 hsc) hsc'', ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact hu.2.trans (max_le hd hd'')
  · intro h
    obtain ⟨j'', τ'', hl'', hsc'', hd''⟩ :=
      hBR K K p O Vp hAC hCy π U hS (AlgHom.id Λ K) c Q Q' jQ τQ r false hlQ hr.le (fun _ => hr) h
    simp only [Bool.false_eq_true, if_false] at hd''
    have hsym := (hU c.C jP jQ jQ τP τQ τQ hlP.2.1 hlQ.2.1 hlQ.2.1 hsc hsc hd1 hd1).1
    have hu := hU c.C jQ jP j'' τQ τP τ'' hlQ.2.1 hlP.2.1 hl''.2.1
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hlP.2.1 hlQ.2.1 hsc) hsc''
      (by rw [hsym]; exact hd1) (lt_of_le_of_lt hd'' hr)
    refine ⟨c, jP, j'', τP, τ'', hlP, hl'', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_trans hsc hsc'', ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact hu.2.trans (max_le (by rw [hsym]; exact hd) hd'')

end BallChartLift

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def MonomialIdealNormConstOnClosedBall : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ (r : NNReal) (J : IdealSheaf Λ K),
    r < 1 → (∀ R ∈ V, ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, J R = spanIn R {m}) →
    ∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q r false → untiltIdealNorm V J Q = untiltIdealNorm V J P

theorem closedBall_of_valuativePointProperties (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (hVa : VarietyProperties Λ)
    (hMB : MonomialIdealNormConstOnClosedBall Λ p κ red s t φ) : HasSupremumConstantOnClosedBall Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hV hW I _ _ P hPZ Q hQ
  have hAC : MonicPolynomialsHaveRoots Vp := hV.2.2.2.2.2.2
  obtain ⟨W, hWm, hVW⟩ := hW.1
  have hS : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := fun R hR R' hR' O' hO d1 d2 =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated Λ K j F W hWm R (hVW.1 hR) R' (hVW.1 hR') O' hO d1 d2
  have hr1 : (untiltIdealNorm V T P).toNNReal < 1 := by
    obtain ⟨⟨-, -, ⟨R, hR, hc⟩, -⟩, hlt⟩ := id hPZ
    exact Real.toNNReal_lt_one.2
      (BoundaryComponentGluing.untiltIdealNorm_lt_one_of_pow_eq_boundaryIdeal hV.2.2.2.1 hP hM hVa hWm hVW hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.1 hlt hR hc)
  have hTQ : untiltIdealNorm V T Q = untiltIdealNorm V T P :=
    hMB hB K Vp F eqv V T r₀ hV hW P hPZ _ T hr1 hW.2.2.2.2.2.1.2.2 Q hQ
  unfold ballSupNorm
  rw [hTQ]
  congr 1
  ext r
  constructor
  · rintro ⟨Q', hQ', rfl⟩
    exact ⟨Q', (BallChartLift.closedBall_eq_of_mem hBR hAC hS hr1 hQ Q').2 hQ', rfl⟩
  · rintro ⟨Q', hQ', rfl⟩
    exact ⟨Q', (BallChartLift.closedBall_eq_of_mem hBR hAC hS hr1 hQ Q').1 hQ', rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
