import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.BaseMovesCloseUniqueCriterion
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple NNReal

universe u

namespace ChartDistanceSymmetry
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.chartDistance_comm_of_lt_one (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {a b : S →+* WittVector p O} {τa τb : Fin n → O} (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C a τa) (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C b τb)
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C a b) (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C a b < 1) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C b a = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C a b :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap n S) hAC C a b b τa τb τb ha hb hb h h h1 h1).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {a b c : S →+* WittVector p O} {τa τb τc : Fin n → O} (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C a τa) (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C b τb)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C c τc) (hab : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C a b) (hbc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C b c) {r : ℝ≥0} (hr : r < 1)
    (d1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C a b ≤ r) (d2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C b c ≤ r) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C a c ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C a c ≤ r := by
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_trans hab hbc, ?_⟩
  have s := chartDistance_comm_of_lt_one V hAC C ha hb hab (lt_of_le_of_lt d1 hr)
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap n S) hAC C b a c τb τa τc hb ha hc (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift ha hb hab) hbc
    (by rw [s]; exact lt_of_le_of_lt d1 hr) (lt_of_le_of_lt d2 hr)).2
  rw [s] at this
  exact this.trans (max_le d1 d2)
end ChartDistanceSymmetry

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.baseMovesCloseSymmTrans_of_moveLiftIsLiftWithinDist (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hPt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsUntiltPointOfLift k) (hRe : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsRestrictionPreservingLifts k) (hBL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.GradedDataBaseLiftIsLift k)
    (hLS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftsOfSamePointNear k) (hMD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MoveLiftIsLiftWithinDist.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.BaseMovesCloseSymmTrans k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN hp hBase hk hAC hStd r₁ r₂ r₃ R₁ R₂ R₃ D₁ D₂ D₃ P
    j₁ τ₁ j₂ τ₂ j₃ τ₃ β₁ β₂ β₃ hP hL₁ hL₂ hL₃
  obtain ⟨_, _, eB, sB, φB, hW⟩ := hk
  obtain ⟨τB₁, hB₁, hn₁, hd₁⟩ := hBL K K' p t F₀ N X' V O Vp hAC r₁ R₁ D₁ P j₁ τ₁ hL₁
  obtain ⟨τB₂, hB₂, hn₂, hd₂⟩ := hBL K K' p t F₀ N X' V O Vp hAC r₂ R₂ D₂ P j₂ τ₂ hL₂
  obtain ⟨τB₃, hB₃, hn₃, hd₃⟩ := hBL K K' p t F₀ N X' V O Vp hAC r₃ R₃ D₃ P j₃ τ₃ hL₃
  obtain ⟨PB, hPB⟩ := hRe K K' p O Vp t (IsScalarTower.toAlgHom k K K') P
  have hPB₁ := hPB _ _ D₁.cB _ _ hB₁
  have hPB₂ := hPB _ _ D₂.cB _ _ hB₂
  have hPB₃ := hPB _ _ D₃.cB _ _ hB₃
  set ϖ := Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i) with hϖ
  have hϖ1 : ϖ < 1 := hL₁.2.1.2.2
  have hr : ϖ ^ (N + 1) < 1 := pow_lt_one₀ zero_le hϖ1 (by omega)
  have hsep := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hρ : ∀ (n : ℕ) (τ : Fin n → O) (α : Fin n → ℕ), Vp.v (∏ i, τ i ^ α i) < 1 →
      Vp.v (∏ i, τ i ^ α i) ^ N < 1 := fun n τ α h => pow_lt_one₀ zero_le h (by omega)
  refine ⟨?_, ?_⟩
  · intro hM jb₂ jb₁ hjb₂M hjb₁M hjb₂D hjb₁D Q' τq j''' τ''' hQ'₂ hQ'₁
    obtain ⟨md₁L, md₁d⟩ := hMD Vp _ _ hAC D₁.cB.C N (j₁.comp D₁.B.L.Φ) jb₁ τB₁ β₁ hN hB₁.2.1 hjb₁M hjb₁D
    obtain ⟨md₂L, -⟩ := hMD Vp _ _ hAC D₂.cB.C N (j₂.comp D₂.B.L.Φ) jb₂ τB₂ β₂ hN hB₂.2.1 hjb₂M hjb₂D
    obtain ⟨Q, hQ⟩ := hPt K p O Vp κ red eB mt sB t φB hW F₀.π F₀.X D₁.cB (fun R hR i => F₀.algebraMap_mem_boundaryIdeal R (D₁.cB.sub hR) i) jb₁ τB₁ md₁L hjb₁D
    have h1 := hρ _ τB₁ D₁.cB.C.α hB₁.2.1.2.2
    obtain ⟨j'', τ'', hQ₂, -, -⟩ := hBR K K p O Vp hAC hCy F₀.π F₀.X hsep (AlgHom.id k K) D₂.cB PB Q
      (j₂.comp D₂.B.L.Φ) τB₂ _ false hPB₂ h1.le (fun _ => h1)
      ⟨D₁.cB, j₁.comp D₁.B.L.Φ, jb₁, τB₁, τB₁, hPB₁, hQ, hjb₁M.1, by simpa using md₁d⟩
    obtain ⟨hc, hd⟩ := hM jb₁ jb₂ hjb₁M hjb₂M hjb₁D hjb₂D Q τB₁ j'' τ'' hQ hQ₂
    have s := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.chartDistance_comm_of_lt_one Vp hAC D₂.cB.C md₂L hQ₂.2.1 hc (lt_of_le_of_lt hd hr)
    obtain ⟨jst, τst, hQst, hcst, hdst⟩ := hBR K K p O Vp hAC hCy F₀.π F₀.X hsep (AlgHom.id k K) D₁.cB Q Q'
      jb₁ τB₁ _ false hQ hr.le (fun _ => hr)
      ⟨D₂.cB, j'', jb₂, τ'', τq, hQ₂, hQ'₂, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift md₂L hQ₂.2.1 hc, by simpa [s] using hd⟩
    obtain ⟨hc0, hd0⟩ := hLS K K p O Vp t hAC F₀.π F₀.X D₁.cB (AlgHom.id k K) Q' jst j''' τst τ''' hQst hQ'₁
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le Vp hAC D₁.cB.C md₁L hQst.2.1 hQ'₁.2.1 hcst hc0 hr (by simpa using hdst) (by rw [hd0]; exact zero_le)
  · intro h12 h23 jb₁ jb₃ hjb₁M hjb₃M hjb₁D hjb₃D Q τq j'' τ'' hQ₁ hQ₃
    obtain ⟨md₁L, md₁d⟩ := hMD Vp _ _ hAC D₁.cB.C N (j₁.comp D₁.B.L.Φ) jb₁ τB₁ β₁ hN hB₁.2.1 hjb₁M hjb₁D
    obtain ⟨md₃L, -⟩ := hMD Vp _ _ hAC D₃.cB.C N (j₃.comp D₃.B.L.Φ) jb₃ τB₃ β₃ hN hB₃.2.1 hjb₃M hjb₃D
    have h1 := hρ _ τB₁ D₁.cB.C.α hB₁.2.1.2.2
    have h2 := hρ _ τB₂ D₂.cB.C.α hB₂.2.1.2.2
    obtain ⟨jQ₂, τQ₂, hQQ₂, -, -⟩ := hBR K K p O Vp hAC hCy F₀.π F₀.X hsep (AlgHom.id k K) D₂.cB PB Q
      (j₂.comp D₂.B.L.Φ) τB₂ _ false hPB₂ h1.le (fun _ => h1)
      ⟨D₁.cB, j₁.comp D₁.B.L.Φ, jb₁, τB₁, τq, hPB₁, hQ₁, hjb₁M.1, by simpa using md₁d⟩
    obtain ⟨jb₂, hjb₂M, hjb₂L, hjb₂D, hjb₂C, hjb₂d⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftExists Vp D₂.cB.n D₂.cB.S hAC D₂.cB.C N
      (j₂.comp D₂.B.L.Φ) τB₂ β₂ hN hB₂.2.1 (fun i => Vp.le_one _)
    obtain ⟨Q₂, hQ₂₂⟩ := hPt K p O Vp κ red eB mt sB t φB hW F₀.π F₀.X D₂.cB (fun R hR i => F₀.algebraMap_mem_boundaryIdeal R (D₂.cB.sub hR) i) jb₂ τB₂ hjb₂L hjb₂D
    have hsup : Finset.univ.sup (fun i => Vp.v (β₂ i)) ≤ 1 := Finset.sup_le fun i _ => Vp.le_one _
    obtain ⟨j₂₃, τ₂₃, hQ₂₃, -, -⟩ := hBR K K p O Vp hAC hCy F₀.π F₀.X hsep (AlgHom.id k K) D₃.cB PB Q₂
      (j₃.comp D₃.B.L.Φ) τB₃ _ false hPB₃ h2.le (fun _ => h2)
      ⟨D₂.cB, j₂.comp D₂.B.L.Φ, jb₂, τB₂, τB₂, hPB₂, hQ₂₂, hjb₂C, by
        show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C _ _ ≤ _
        rw [hjb₂d.1]; exact mul_le_of_le_one_right zero_le hsup⟩
    obtain ⟨hc12, hd12⟩ := h12 jb₁ jb₂ hjb₁M hjb₂M hjb₁D hjb₂D Q τq jQ₂ τQ₂ hQ₁ hQQ₂
    obtain ⟨hc23, hd23⟩ := h23 jb₂ jb₃ hjb₂M hjb₃M hjb₂D hjb₃D Q₂ τB₂ j₂₃ τ₂₃ hQ₂₂ hQ₂₃
    obtain ⟨jst, τst, hQst, hcst, hdst⟩ := hBR K K p O Vp hAC hCy F₀.π F₀.X hsep (AlgHom.id k K) D₃.cB Q₂ Q
      j₂₃ τ₂₃ _ false hQ₂₃ hr.le (fun _ => hr) ⟨D₂.cB, jb₂, jQ₂, τB₂, τQ₂, hQ₂₂, hQQ₂, hc12, hd12⟩
    obtain ⟨hc0, hd0⟩ := hLS K K p O Vp t hAC F₀.π F₀.X D₃.cB (AlgHom.id k K) Q jst j'' τst τ'' hQst hQ₃
    obtain ⟨hcA, hdA⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le Vp hAC D₃.cB.C md₃L hQ₂₃.2.1 hQst.2.1 hc23 hcst hr hd23 (by simpa using hdst)
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le Vp hAC D₃.cB.C md₃L hQst.2.1 hQ₃.2.1 hcA hc0 hr hdA (by rw [hd0]; exact zero_le)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
