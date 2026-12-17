import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.UntiltNormEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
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


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltNorm
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.constantCoeff_mem_span_untiltGenerator (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {P₁ : UntiltPoint Vp k K' tt} {j₁ : D.c.S →+* WittVector p O}
    {τ₁ : Fin D.c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P₁ j₁ τ₁)
    {ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    {Φ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)} (hFF : ιB (D.cB.C.definingEquation p) = Φ)
    (hcc : ∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s)) :
    MvPowerSeries.constantCoeff Φ ∈ Ideal.span {P₁.ξ} := by
  rw [← hFF, hcc, D.B.L.map_equation_eq_unit_mul, map_mul, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hL]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.seminorm_eq_untiltNorm_constantCoeff (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {P₁ : UntiltPoint Vp k K' tt}
    {j₁ : D.c.S →+* WittVector p O} {τ₁ : Fin D.c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P₁ j₁ τ₁)
    {Φ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    (hΦ : MvPowerSeries.constantCoeff Φ ∈ Ideal.span {P₁.ξ})
    {ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    (hcc : ∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s))
    (ι0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB →+* (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {Φ}))
    (h1 : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
      ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, hs⟩ = Ideal.Quotient.mk _ (ιB sB))
    (h2 : ∀ a, ∃ ha : X'.v a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB, ι0 ⟨_, ha⟩ = Ideal.Quotient.mk _
      (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))
    (y : K') (hy : y ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) (g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O))
    (hg : Ideal.Quotient.mk _ g = ι0 ⟨y, hy⟩) :
    P₁.seminorm y = (untiltNorm Vp P₁.ξ (MvPowerSeries.constantCoeff g) : ℝ) := by
  obtain ⟨c1, -, -, -, -, c6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P₁.ξ P₁.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos (baseChartAdjoinVariables_le_support D hL hy), eval_baseChartAdjoinVariables_eq_constantCoeff D hL hΦ hcc ι0 h1 h2 y hy g hg, c6, c1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eval_mul_monomial (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (hIsMonomialBaseLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsMonomialBaseLift D.B) {j₁ : D.c.S →+* WittVector p O}
    {τ₁ : Fin D.c.n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.c.C j₁ τ₁) {τB : Fin D.cB.n → O}
    (hjB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.cB.C (j₁.comp D.B.L.Φ) τB) (ρ : O)
    {ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    (ht : ∀ i, ιB (D.cB.C.coord i) = MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.coord i))) +
        MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.logFactor i)) * WittVector.teichmuller p ρ) *
          MvPowerSeries.X (Fin.castAdd l i))
    {Φ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    (ι0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB →+* (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {Φ}))
    (h1 : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
      ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, hs⟩ = Ideal.Quotient.mk _ (ιB sB))
    (h2 : ∀ a, ∃ ha : X'.v a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB, ι0 ⟨_, ha⟩ = Ideal.Quotient.mk _
      (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))
    (ev : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →+* WittVector p O)
    (hevC : ∀ a, ev (MvPowerSeries.C a) = a) {ε : Fin (D.cB.n + l) → O}
    (hevX : ∀ i, ev (MvPowerSeries.X i) = WittVector.teichmuller p (ε i)) (hε : ∀ i, Vp.v (ε i) < 1)
    {ξ' : WittVector p O} (hξ' : IsDistinguished Vp ξ') (hevΦ : ev Φ ∈ Ideal.span {ξ'})
    (w : K') (e : Fin D.cB.n → ℕ) (b : Fin l → ℕ) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) (he : ∀ j ∉ D.cB.C.xs, e j = 0)
    (ha : w * (algebraMap K K' ((∏ j, D.cB.xA j ^ e j : D.cB.A) : K) * ∏ a, X'.v a ^ b a) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB)
    (g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (hg : Ideal.Quotient.mk _ g = ι0 ⟨_, ha⟩)
    (Gw : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (hGw : Ideal.Quotient.mk _ Gw = ι0 ⟨w, hw⟩) :
    untiltNorm Vp ξ' (ev g) = untiltNorm Vp ξ' (ev Gw) *
      (Vp.v (∏ j, τB j ^ e j) * ∏ a, Vp.v (∏ i, τ₁ i ^ D.B.av a i) ^ b a) := by
  obtain ⟨hs, e1⟩ := h1 (∏ j, D.cB.xA j ^ e j) (∏ j, D.cB.C.coord j ^ e j) (by simp only [map_prod, map_pow, D.cB.hx])
  choose hva e2 using h2
  set G : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) := Gw * (ιB (∏ j, D.cB.C.coord j ^ e j) *
    ∏ a, (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))) ^ b a) with hG
  have ex : (⟨_, ha⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) = ⟨w, hw⟩ * (⟨_, hs⟩ * ∏ a, (⟨X'.v a, hva a⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) ^ b a) :=
    Subtype.ext (by simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow])
  have hmk : Ideal.Quotient.mk (Ideal.span {Φ}) g = Ideal.Quotient.mk _ G := by
    rw [hg, ex, map_mul, map_mul, e1, hG]
    simp only [map_mul, map_prod, map_pow, e2, hGw]
  have hmem : g - G ∈ Ideal.span {Φ} := Ideal.Quotient.eq.1 hmk
  have hev : ev g - ev G ∈ Ideal.span {ξ'} := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
    rw [← map_sub, ← hr, map_mul]
    exact Ideal.mul_mem_left _ _ hevΦ
  rw [untiltNorm_eq_of_sub_mem_span Vp hξ' hev]
  have hN : ∀ x, untiltNorm Vp ξ' x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ' x := fun _ => rfl
  have hB := untiltNorm_eval_baseMonomial Vp ev hevC hevX hε hξ' D.cB.C (j₁.comp D.B.L.Φ) τB hjB ρ ιB (Fin.castAdd l) ht e he
  have hV : ∀ a, untiltNorm Vp ξ' (ev (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a)))) =
      Vp.v (∏ i, τ₁ i ^ D.B.av a i) := fun a => by
    rw [untiltNorm_eval_C_mul_one_add_X Vp ev hevC hevX hε hξ', untiltNorm_baseLogLift_var Vp D.B hIsMonomialBaseLift hj hξ' a]
  rw [hN, hG, map_mul ev, map_mul ev, map_prod ev, map_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ'),
    map_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ'), map_prod (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ'), ← hN, ← hN, hB]
  congr 2
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow ev, map_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ'), ← hN, hV a]

end

end UntiltNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
