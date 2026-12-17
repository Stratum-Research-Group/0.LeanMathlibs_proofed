import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.NormalizedBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.unitsPreservedAtBallPoints (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : UnitsPreservedAtBallPoints Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd R D hIsMonomialBaseLift P₁ j₁ τ₁ τB ρ ιB h _ hL hBaseLift hπB _ hFF
    hcc ht ε ψ hψ ι0 h1 h2 r f hfA hf0 hfv hBnR hBn1 κb hκb x hx hx1 g hg
  have hj := hL.2.1
  have hπ0 : Vp.v (∏ i, τB i ^ D.cB.C.α i) < 1 := by rw [hπB]; exact hj.2.2
  have hdist : IsDistinguished Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) := isDistinguished_apply_distinguishedPowerSeries Vp _ h ψ hπ0
  have hΦ0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.constantCoeff_mem_span_untiltGenerator D hL hFF hcc
  obtain ⟨mm, hm⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.exists_mul_pow_mem_of_mem_normalizedBlowupChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.isIntegrallyClosedIn_baseChartAdjoinVariables X' D.cB) f hfA hf0 hx
  have haB : x * f 0 ^ mm ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) f := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.le_normalizedBlowupChart _ f hm
  have hf0B : f 0 ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) f := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.le_normalizedBlowupChart _ f (hfA 0)
  obtain ⟨F0, hF0⟩ := Ideal.Quotient.mk_surjective (ι0 ⟨f 0, hfA 0⟩)
  obtain ⟨Ga, hGa⟩ := Ideal.Quotient.mk_surjective (ι0 ⟨x * f 0 ^ mm, hm⟩)
  have hκa : κb ⟨x * f 0 ^ mm, haB⟩ = κb ⟨x, hx⟩ * κb ⟨f 0, hf0B⟩ ^ mm := by
    rw [← map_pow, ← map_mul]
    exact congrArg κb (Subtype.ext (by simp))
  have hmk : Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h}) Ga =
      Ideal.Quotient.mk _ (g * F0 ^ mm) := by
    rw [hGa, ← hκb _ hm haB, hκa, map_mul, map_pow, hg, hF0, hκb _ (hfA 0) hf0B]
  have hmem := Ideal.Quotient.eq.1 hmk
  have hccm : MvPowerSeries.constantCoeff Ga - MvPowerSeries.constantCoeff g * MvPowerSeries.constantCoeff F0 ^ mm ∈
      Ideal.span {P₁.ξ} := by
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 hmem
    have ex := congrArg MvPowerSeries.constantCoeff hr'
    rw [map_mul, map_sub, map_mul, map_pow] at ex
    rw [← ex]
    exact Ideal.mul_mem_left _ _ hΦ0
  have hOy : Ideal.Quotient.mk (Ideal.span {P₁.ξ}) (MvPowerSeries.constantCoeff Ga) =
      Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff g) * Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff F0) ^ mm := by
    rw [← map_pow, ← map_mul]
    exact Ideal.Quotient.eq.2 hccm
  have ea := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.eval_baseChartAdjoinVariables_eq_constantCoeff D hL hΦ0 hcc ι0 h1 h2 _ hm Ga hGa
  have ef := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.eval_baseChartAdjoinVariables_eq_constantCoeff D hL hΦ0 hcc ι0 h1 h2 (f 0) (hfA 0) F0 hF0
  have hxR : x ∈ P₁.R := hBnR hx
  have hprod : P₁.η ⟨x * f 0 ^ mm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL hm⟩ = P₁.η ⟨x, hxR⟩ * P₁.η ⟨f 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL (hfA 0)⟩ ^ mm := by
    rw [← map_pow, ← map_mul]
    exact congrArg P₁.η (Subtype.ext (by simp))
  obtain ⟨c1, c2, -, -, c5, c6, -⟩ := hStd.2.2.2.2.2 P₁.ξ P₁.dist
  haveI : IsDomain (UntiltRing Vp P₁.ξ) := c2
  haveI : IsDomain (UntiltField Vp P₁.ξ) := IsFractionRing.isDomain (UntiltRing Vp P₁.ξ)
  have hne : P₁.η ⟨f 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL (hfA 0)⟩ ≠ 0 := by
    intro h0
    apply hfv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL (hfA 0))
    unfold UntiltPoint.seminorm
    rw [dif_pos (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL (hfA 0)), h0, (c5 0).2 rfl]
    rfl
  have key : algebraMap (UntiltRing Vp P₁.ξ) (UntiltField Vp P₁.ξ) (Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff g)) =
      P₁.η ⟨x, hxR⟩ := by
    have ex : algebraMap (UntiltRing Vp P₁.ξ) (UntiltField Vp P₁.ξ) (Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff g)) *
        P₁.η ⟨f 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL (hfA 0)⟩ ^ mm = P₁.η ⟨x, hxR⟩ * P₁.η ⟨f 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support D hL (hfA 0)⟩ ^ mm := by
      rw [← hprod, ea, hOy, map_mul, map_pow, ef]
    exact mul_right_cancel₀ (pow_ne_zero mm hne) ex
  have hu : untiltNorm Vp P₁.ξ (MvPowerSeries.constantCoeff g) = 1 := by
    have hv : P₁.seminorm x = (untiltFieldNorm Vp P₁.ξ (P₁.η ⟨x, hxR⟩) : ℝ) := by
      unfold UntiltPoint.seminorm; rw [dif_pos hxR]
    rw [hx1, ← key, c6, c1] at hv
    exact_mod_cast hv.symm
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eq_one_of_constantCoeff Vp P₁.dist hdist hψ g hu

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
