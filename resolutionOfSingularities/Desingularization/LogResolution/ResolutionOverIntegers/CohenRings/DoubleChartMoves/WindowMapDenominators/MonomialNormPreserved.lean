import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.UntiltNormSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointTilts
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.algHom_C {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ}
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (a : WittVector p O) :
    ψ (MvPowerSeries.C a) = a := by
  show ψ (algebraMap _ _ a) = a
  rw [ψ.commutes]; rfl

end UntiltNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.monomialNormPreservedAtBallPoints (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : MonomialNormPreservedAtBallPoints Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd R D hIsMonomialBaseLift P₁ j₁ τ₁ τB ρ ιB h _ hL hBaseLift hπB _ hFF
    hcc ht ε ψ hψ ι0 h1 h2 w ee b hw _ hw1 he ha g hg
  have hj := hL.2.1
  have hπ0 : Vp.v (∏ i, τB i ^ D.cB.C.α i) < 1 := by rw [hπB]; exact hj.2.2
  have hdist : IsDistinguished Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) := isDistinguished_apply_distinguishedPowerSeries Vp _ h ψ hπ0
  have hΦ0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.constantCoeff_mem_span_untiltGenerator D hL hFF hcc
  obtain ⟨Gw, hGw⟩ := Ideal.Quotient.mk_surjective (ι0 ⟨w, hw⟩)
  have hw1' : untiltNorm Vp P₁.ξ (MvPowerSeries.constantCoeff Gw) = 1 := by
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.seminorm_eq_untiltNorm_constantCoeff D hL hΦ0 hcc ι0 h1 h2 w hw Gw hGw
    rw [hw1] at this
    exact_mod_cast this.symm
  have hψw : untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ Gw) = 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eq_one_of_constantCoeff Vp P₁.dist hdist hψ Gw hw1'
  have c1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eval_mul_monomial D hIsMonomialBaseLift hj hBaseLift ρ ht ι0 h1 h2 (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →+* WittVector p O)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.algHom_C ψ) hψ.2 hψ.1 hdist (Ideal.subset_span rfl) w ee b hw he ha g hg Gw hGw
  have c0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eval_mul_monomial D hIsMonomialBaseLift hj hBaseLift ρ ht ι0 h1 h2 MvPowerSeries.constantCoeff (fun a => MvPowerSeries.constantCoeff_C a)
    (ε := fun _ => 0) (fun i => by simp) (fun i => by simp) P₁.dist hΦ0 w ee b hw he ha g hg Gw hGw
  have hv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.seminorm_eq_untiltNorm_constantCoeff D hL hΦ0 hcc ι0 h1 h2 _ ha g hg
  rw [hv]
  have c1' : untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) =
      untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ Gw) *
        (Vp.v (∏ j, τB j ^ ee j) * ∏ a, Vp.v (∏ i, τ₁ i ^ D.B.av a i) ^ b a) := c1
  rw [c1', c0, hψw, hw1']

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
