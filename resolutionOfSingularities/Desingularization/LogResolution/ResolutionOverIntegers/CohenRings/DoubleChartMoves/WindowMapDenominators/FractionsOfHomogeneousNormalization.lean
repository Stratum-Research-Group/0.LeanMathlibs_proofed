import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.InhomogeneousFractionsWithBoundaryDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.HomogeneousFractionsOfBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousLocalizationFraction
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.GradedNormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupGeneratorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.HomogeneousChartOfProdAffineSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.HomogeneousFractionsAndCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsHomogeneousFraction_of_normalizationIsHomogeneous (k : Type u) [CommRing k] (hG : NormalizationIsHomogeneous k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ExistsHomogeneousFractionWithBoundaryDenominator k :=
  existsHomogeneousFraction_of_gradedNormalizedBlowupDenominator k (homogeneousLocalizationFraction k) hG (normalizedBlowupGeneratorChart k) (gradedNormalizedBlowupDenominator_of_homogeneousLocalizationFraction k (homogeneousLocalizationFraction k)) (existsHomogeneousChartOfProdAffineSpace k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsFractionWithBoundaryDenominator_of_normalizationIsHomogeneous (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hG : NormalizationIsHomogeneous Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsFractionWithBoundaryDenominator Λ p κ red s t φ := by
  classical
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hstd cB R hR h1 hA h hh
  by_cases hex : ∃ l₀, h ∈ X'.F.G.pc l₀
  · obtain ⟨l₀, hl₀⟩ := hex
    obtain ⟨a, ha, s, hs, hsM, he, ls, h1', h2'⟩ :=
      existsHomogeneousFraction_of_normalizationIsHomogeneous Λ hG K K' p t F₀ N X' V O Vp hstd cB R hR h1 hA h hh l₀ hl₀
    refine ⟨a, ha, s, hs, hsM, he, fun l' hl' => ?_⟩
    by_cases h0 : h = 0
    · have hs0 : s ≠ 0 := hsM.2.1
      have ha0 : a = 0 := by
        rw [h0, eq_comm, div_eq_zero_iff] at he
        exact he.resolve_right hs0
      exact ⟨ls, by rw [ha0]; exact Submodule.zero_mem _, h2'⟩
    · have : l' = l₀ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.eq_of_mem_piece_of_mem_piece X'.F.G h0 hl' hl₀
      subst this
      exact ⟨ls, h1', h2'⟩
  · obtain ⟨a, ha, s, hs, hsM, he⟩ := existsFractionWithBoundaryDenominatorInhomogeneous Λ K K' p t F₀ N X' V O Vp hstd cB R hR h1 hA h hh
    exact ⟨a, ha, s, hs, hsM, he, fun l' hl' => (hex ⟨l', hl'⟩).elim⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
