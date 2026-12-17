import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MoveLiftParamsCongr
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallOfOpenBall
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple NNReal

universe u

namespace ChartDistanceSymmetry
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.mem_span_singleton_of_v_eq (V : PerfectCompleteValuation p O) {a b x : O} (hab : V.v a = V.v b)
    (hx : x ∈ Ideal.span {a}) : x ∈ Ideal.span {b} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  exact dvd_trans (V.dvd_of_le a b hab.le) hx

end ChartDistanceSymmetry

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.baseMovesCloseUnique_of_liftMonomialNormEqIdealNorm (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hPt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsUntiltPointOfLift k) (hRe : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsRestrictionPreservingLifts k) (hBL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.GradedDataBaseLiftIsLift k)
    (hLN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftMonomialNormEqIdealNorm k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.BaseMovesCloseUnique k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN hp hBase hk hAC hStd r₁ r₂ R₁ R₂ D₁ D₂ P j₁ τ₁ j₂ τ₂
    β β' β'' hP hL₁ hL₂ hM' hM''
  obtain ⟨_, _, eB, sB, φB, hW⟩ := hk
  obtain ⟨τB₁, hB₁, hn₁, hd₁⟩ := hBL K K' p t F₀ N X' V O Vp hAC r₁ R₁ D₁ P j₁ τ₁ hL₁
  obtain ⟨τB₂, hB₂, hn₂, hd₂⟩ := hBL K K' p t F₀ N X' V O Vp hAC r₂ R₂ D₂ P j₂ τ₂ hL₂
  obtain ⟨PB, hPB⟩ := hRe K K' p O Vp t (IsScalarTower.toAlgHom k K K') P
  have hPB₁ := hPB _ _ D₁.cB _ _ hB₁
  have hPB₂ := hPB _ _ D₂.cB _ _ hB₂
  have e₁ := hLN K K' p κ red eB mt sB t φB hW F₀ N X' V O Vp hN hBase hAC hStd D₁.c P j₁ τ₁ hP hL₁
  have e₂ := hLN K K' p κ red eB mt sB t φB hW F₀ N X' V O Vp hN hBase hAC hStd D₂.c P j₂ τ₂ hP hL₂
  have e12 : Vp.v (∏ i, τ₂ i ^ D₂.c.C.α i) = Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i) := by
    apply NNReal.coe_injective; rw [e₁, e₂]
  set ϖ := Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i) with hϖ
  have hϖ1 : ϖ < 1 := hL₁.2.1.2.2
  have hB2ϖ : Vp.v (∏ i, τB₂ i ^ D₂.cB.C.α i) = ϖ := by rw [hn₂, e12]
  have hB1ϖ : Vp.v (∏ i, τB₁ i ^ D₁.cB.C.α i) = ϖ := hn₁
  obtain ⟨jb, hjbM, hjbL, hjbD, hjbC, hjbd⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftExists Vp D₁.cB.n D₁.cB.S hAC D₁.cB.C N (j₁.comp D₁.B.L.Φ) τB₁ β hN
    hB₁.2.1 (fun i => Vp.le_one _)
  obtain ⟨Q, hQ⟩ := hPt K p O Vp κ red eB mt sB t φB hW F₀.π F₀.X D₁.cB
    (fun R hR i => F₀.algebraMap_mem_boundaryIdeal R (D₁.cB.sub hR) i) jb τB₁ hjbL hjbD
  have hsup : ∀ (n : ℕ) (γ : Fin n → O), Finset.univ.sup (fun i => Vp.v (γ i)) ≤ 1 :=
    fun n γ => Finset.sup_le fun i _ => Vp.le_one _
  have hϖN : ϖ ^ N < 1 := pow_lt_one₀ zero_le hϖ1 (by omega)
  have hIn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (AlgHom.id k K) PB Q (ϖ ^ N) false := by
    refine ⟨D₁.cB, j₁.comp D₁.B.L.Φ, jb, τB₁, τB₁, hPB₁, hQ, hjbC, ?_⟩
    show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₁.cB.C (j₁.comp D₁.B.L.Φ) jb ≤ ϖ ^ N
    rw [hjbd.1, hB1ϖ]
    exact mul_le_of_le_one_right zero_le (hsup _ β)
  obtain ⟨j'', τ'', hQ₂, -, -⟩ := hBR K K p O Vp hAC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) F₀.π F₀.X (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var)
    (AlgHom.id k K) D₂.cB PB Q (j₂.comp D₂.B.L.Φ) τB₂ (ϖ ^ N) false hPB₂ hϖN.le (fun _ => hϖN) hIn
  obtain ⟨jb', hjb'M, hjb'L, hjb'D, hjb'C, hjb'd⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftExists Vp D₂.cB.n D₂.cB.S hAC D₂.cB.C N (j₂.comp D₂.B.L.Φ) τB₂
    β' hN hB₂.2.1 (fun i => Vp.le_one _)
  obtain ⟨jb'', hjb''M, hjb''L, hjb''D, hjb''C, hjb''d⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftExists Vp D₂.cB.n D₂.cB.S hAC D₂.cB.C N
    (j₂.comp D₂.B.L.Φ) τB₂ β'' hN hB₂.2.1 (fun i => Vp.le_one _)
  obtain ⟨hc', hd'⟩ := hM' jb jb' hjbM hjb'M hjbD hjb'D Q τB₁ j'' τ'' hQ hQ₂
  obtain ⟨hc'', hd''⟩ := hM'' jb jb'' hjbM hjb''M hjbD hjb''D Q τB₁ j'' τ'' hQ hQ₂
  have hϖN1 : ϖ ^ (N + 1) < 1 := pow_lt_one₀ zero_le hϖ1 (by omega)
  have hU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp D₂.cB.n D₂.cB.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap _ _) hAC D₂.cB.C
  have hL'' := hQ₂.2.1
  have s' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C j'' jb' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb' j'' :=
    (hU jb' j'' j'' _ _ _ hjb'L hL'' hL'' hc' hc' (lt_of_le_of_lt hd' hϖN1) (lt_of_le_of_lt hd' hϖN1)).1
  have s'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C j'' jb'' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb'' j'' :=
    (hU jb'' j'' j'' _ _ _ hjb''L hL'' hL'' hc'' hc'' (lt_of_le_of_lt hd'' hϖN1) (lt_of_le_of_lt hd'' hϖN1)).1
  have hdd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb' jb'' ≤ ϖ ^ (N + 1) := by
    have := (hU j'' jb' jb'' _ _ _ hL'' hjb'L hjb''L (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hjb'L hL'' hc')
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hjb''L hL'' hc'') (by rw [s']; exact lt_of_le_of_lt hd' hϖN1)
      (by rw [s'']; exact lt_of_le_of_lt hd'' hϖN1)).2
    rw [s', s''] at this
    exact this.trans (max_le hd' hd'')
  have hMI := moveLiftParamsCongrOfClose Vp D₂.cB.n D₂.cB.S hAC D₂.cB.C N (j₂.comp D₂.B.L.Φ) jb' jb'' τB₂ β' β'' hN hB₂.2.1 hd₂
    hjb'M hjb''M hjb'D hjb''D (by rw [hB2ϖ]; exact hdd)
  intro i
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.mem_span_singleton_of_v_eq Vp hB2ϖ (hMI i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
