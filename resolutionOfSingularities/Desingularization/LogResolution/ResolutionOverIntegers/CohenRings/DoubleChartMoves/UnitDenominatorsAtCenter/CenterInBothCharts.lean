import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonCenterOfChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SeparatedBlowupModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization NNReal

universe u

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.centerInBothChartsOfLifts (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension.ExistsCenterInBothChartsOfChartLifts k := by
  intro p _ κ _ red m t K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp _ _ _ hloc _ hStd r₁ r₂ R₁ R₂ D₁ D₂ P j₁ τ₁ j₂ τ₂ hP hL₁ hL₂
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨_, _, e0, s0, φ0, hB⟩ := hloc
  have : IsNoetherianRing k := hB.noeth
  obtain ⟨hb, hv, hi⟩ := chartAxioms_and_properties_of_isNoetherianRing (k := k)
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hStd.2.2.2
  subst hWJ
  have hsep : IsSeparated (normalizedBlowup X'.F.X J) := isSeparated_normalizedBlowup (K := K') hb hv hi X'.F.var hJ.1
  obtain ⟨S₁, hS₁, hc₁⟩ := exists_isCenter_mem_spec_of_isChartLift hC D₁.c hL₁
  obtain ⟨S₂, hS₂, hc₂⟩ := exists_isCenter_mem_spec_of_isChartLift hC D₂.c hL₂
  have e : S₁ = S₂ := eq_of_isCenter_of_isSeparated hC hsep P (hVW.1 (D₁.c.sub hS₁)) (hVW.1 (D₂.c.sub hS₂)) hc₁ hc₂
  subst e
  refine ⟨S₁, hS₁, hS₂, ?_, ?_⟩
  · intro h1
    obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 (D₁.c.sub hS₁))
    have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_dominates P hc₁ hd₀
    have hbdd : BddAbove {t | ∃ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ X'.F.π R, t = P.seminorm f} := by
      refine ⟨1, ?_⟩
      rintro t ⟨R₃, hR₃, hc₃, f, hf, rfl⟩
      exact (hc₃.2 f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR₃ hf)).1
    have hleX : ∀ R₃ ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₃ → ∀ f ∈ X'.F.π R₃, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P :=
      fun R₃ hR₃ hc₃ f hf => le_csSup hbdd ⟨R₃, hR₃, hc₃, f, hf, rfl⟩
    have hb0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P :=
      (seminorm_nonneg hC P _).trans (hleX R₀ hR₀ hc₀ _ (X'.F.pπ R₀ hR₀))
    have hT : {f | ∃ R₃ ∈ X'.F.X, Dominates S₁ R₃ ∧ f ∈ X'.F.π R₃} ⊆ P.R := by
      rintro f ⟨R₃, hR₃, hd, hf⟩
      exact hc₁.1 (hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR₃ hf))
    have hv1 := seminorm_le_of_mem_spanIn hC P hc₁.1 (fun f hf => (hc₁.2 f hf).1) hT hb0 (by
      rintro t ⟨R₃, hR₃, hd, ht⟩
      exact hleX R₃ hR₃ (isCenter_of_dominates P hc₁ hd) t ht) 1 h1
    rw [seminorm_one hC P] at hv1
    exact absurd hP.2.2.2 (not_lt.2 hv1)
  · intro a s has hs
    have hv : P.seminorm (a : K') = 1 :=
      le_antisymm (hc₁.2 _ hs.1).1 (not_lt.1 fun h => (hc₁.2 _ hs.1).2.1 h hs)
    have e1 := UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL₁ a s has
    refine le_antisymm (Vp.le_one _) (not_lt.1 fun hlt => ?_)
    have h2 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.untiltNorm_lt_one_iff_constantCoeff P.dist (j₁ s)).2 hlt
    have e1' : P.seminorm (a : K') = (untiltNorm Vp P.ξ (j₁ s) : ℝ) := e1
    rw [hv] at e1'
    have h3 : (1 : ℝ) < 1 := by
      calc (1 : ℝ) = (untiltNorm Vp P.ξ (j₁ s) : ℝ) := e1'
        _ < 1 := by exact_mod_cast h2
    exact lt_irrefl _ h3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter
