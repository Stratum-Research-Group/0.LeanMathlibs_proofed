import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedToChartExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

theorem moveIsometryOnChartData_of_moveNormalForm (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hTubePointsLift : TubePointsLiftUnderPointHyp Λ p κ red s t φ) (hBallReadOfResidue : BallReadOfResidueStandingHyp Λ p κ red s t φ) (hUntiltPointsInTube : UntiltPointsInTubeUnderPointHyp Λ p κ red s t φ)
    (hMoveNormalForm : MoveNormalFormOnChartDataUnderPointHyp Λ p κ red s t φ) (hMoveOfChartSimilarity : MoveOfChartSimilarityUnderPointHyp Λ p κ red s t φ) : MoveIsometryOnChartData Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V hN O _ _ _ Vp hTC hAC hStd hBO hSupFinite hCy P Q Q' r strict
    hP hMove hQ' hπr hr1 hsr hball
  have hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp := ⟨hN, hAC, hStd, hBO, hSupFinite, hCy⟩
  have hTL := hTubePointsLift hW K K' F₀ N X' V O Vp hS
  have hBR := hBallReadOfResidue hW K K' F₀ N X' V O Vp hS
  have hUT := hUntiltPointsInTube hW K K' F₀ N X' V O Vp hS
  have hMN := hMoveNormalForm hW K K' F₀ N X' V O Vp hS
  have hMR := hMoveOfChartSimilarity hW K K' F₀ N X' V O Vp hS
  obtain ⟨R, hRV, _hcen, h1R, hlift⟩ := hTL P hP
  obtain ⟨r', ⟨D⟩⟩ := hTC R hRV h1R
  let D' := D.toChartDatum
  obtain ⟨jP, τP, hLiftP, hπP⟩ := hlift D.c D.mem
  obtain ⟨β, hβ, Q₀, jQ₀, τQ₀, hLQ₀, hrig, htr⟩ := hMN r' R D P Q jP τP hP hLiftP hMove
  obtain ⟨Q₀', hball₀, hQ₀'T, hMoveT⟩ := htr Q' r strict hr1 hsr hQ' hball
  obtain ⟨jQ₀', τQ₀', hLQ₀', hsc₀, hd₀⟩ := hBR D.c Q₀ Q₀' jQ₀ τQ₀ r strict hLQ₀ hr1 hsr hball₀
  obtain ⟨jβ, hmvP, -, hdistP, -⟩ := moveLiftExists Vp D.cB.n D.cB.S hAC D.cB.C N (jP.comp D.B.L.Φ) _ β hN
    (MoveBallIsometry.isLift_comp_logLift Vp D.B.L hLiftP.2.1) (fun b => (hβ b).le)
  obtain ⟨ρP, hRP, -⟩ := MoveBallIsometry.exists_isReduction Vp D.c.C (r' := D'.r') (fun _ => 1) hLiftP.2.1 (fun _ _ => rfl)
    (fun _ => map_one _) (fun _ => 0)
  obtain ⟨ρBP, hOP⟩ := MoveBallIsometry.exists_isMovePoint Vp D'.τL ρP β hβ
  obtain ⟨jQ₁, τQ₁, hLQ₁, hSim₁, hAQ₁, hRQ₁⟩ := D'.pt hAC jP τP τP (fun _ => 1) β ρP ρBP hLiftP.2.1 (fun _ _ => rfl)
    (fun _ => map_one _) (fun b => (hβ b).le) hRP hOP jβ hmvP hdistP
  obtain ⟨hsc01, hd01⟩ := hrig jβ jQ₁ τQ₁ hmvP hdistP hLQ₁ hSim₁
  have hπP' : Vp.v (∏ i, τP i ^ D.c.C.α i) < r := by
    rw [← hπP, Real.toNNReal_coe] at hπr; exact hπr
  have hπ1 : Vp.v (∏ i, τP i ^ D.c.C.α i) < 1 := hLiftP.2.1.2.2
  have hπ0 : 0 < Vp.v (∏ i, τP i ^ D.c.C.α i) :=
    pos_iff_ne_zero.2 fun h => hLiftP.2.1.2.1 (Vp.eq_zero _ h)
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.c.C jQ₀ jQ₀' < 1 := by
    cases strict
    · simp only [Bool.false_eq_true, if_false] at hd₀; exact lt_of_le_of_lt hd₀ (hsr rfl)
    · simp only [if_true] at hd₀; exact lt_of_lt_of_le hd₀ hr1
  obtain ⟨ϖ, hϖ⟩ := Vp.exists_val (max (Vp.v (∏ i, τP i ^ D.c.C.α i)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.c.C jQ₀ jQ₀'))
    (lt_of_lt_of_le hπ0 (le_max_left _ _)) (max_le hπ1.le hd1.le)
  have hϖ1 : Vp.v ϖ < 1 := by rw [hϖ]; exact max_lt hπ1 hd1
  obtain ⟨-, hult⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp D.c.n D.c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap D.c.n D.c.S) hAC D.c.C jQ₀ jQ₁ jQ₀' τQ₀ τQ₁ τQ₀' hLQ₀.2.1 hLQ₁ hLQ₀'.2.1
    hsc01 hsc₀ (lt_of_le_of_lt hd01 hπ1) hd1
  have hQ₁Q₀' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D.c.C jQ₁ jQ₀' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.c.C jQ₁ jQ₀' ≤ Vp.v ϖ :=
    ⟨ClosedMoveSupremum.isNear_trans (ClosedMoveSupremum.isNear_symm_of_isLift hLQ₀.2.1 hLQ₁ hsc01) hsc₀,
      hϖ ▸ le_trans hult (max_le_max_right _ hd01)⟩
  have hβ' : ∀ b, Vp.v ((-β) b) < 1 := fun b => by rw [Pi.neg_apply, Valuation.map_neg]; exact hβ b
  obtain ⟨jβ', hmv', -, hdist', -⟩ := moveLiftExists Vp D.cB.n D.cB.S hAC D.cB.C N (jQ₀'.comp D.B.L.Φ) _ (-β) hN
    (MoveBallIsometry.isLift_comp_logLift Vp D.B.L hLQ₀'.2.1) (fun b => (hβ' b).le)
  obtain ⟨jP', τP', hLP', -, hSim', hscP, hdP⟩ := MoveBallIsometry.exists_isLift_isSimilar_of_isMoveLift Vp hAC D.c.C D.B N D'.τL D'.inv D'.pt hLiftP.2.1 hβ
    hRP hOP hLQ₁ hAQ₁ hRQ₁ hLQ₀'.2.1 (by rw [hϖ]; exact le_max_left _ _) hϖ1 hQ₁Q₀' hmv' hdist'
  obtain ⟨P', hP'T, hLP'⟩ := hUT D.c P jP jP' τP τP' hP hLiftP hLP'
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp D.c.n D.c.S D.c.C jP' τP' hLP') hscP (lt_of_le_of_lt hdP hϖ1)
  have hmove := hMR r' R D P' Q₀' jP' jQ₀' τP' τQ₀' (-β) jβ' hP'T hQ₀'T hLP' hLQ₀' hβ' hmv' hdist' hSim'
  refine ⟨P', ⟨D.c, jP, jP', τP, τP', hLiftP, hLP', hscP, ?_⟩, hMoveT P' hmove⟩
  cases strict
  · simp only [Bool.false_eq_true, if_false] at hd₀ ⊢
    exact le_trans hdP (by rw [hϖ]; exact max_le hπP'.le hd₀)
  · simp only [if_true] at hd₀ ⊢
    exact lt_of_le_of_lt hdP (by rw [hϖ]; exact max_lt hπP' hd₀)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
