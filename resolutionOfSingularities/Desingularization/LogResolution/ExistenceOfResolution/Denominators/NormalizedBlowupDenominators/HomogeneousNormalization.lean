import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.MonomialDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.GradedNormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousBaseChart
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousBaseChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominatorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousLocalizationFraction
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousMonomialDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousMonomialDenominatorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupGeneratorChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousNormalization
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.homogeneousMonomialDenominator_of_normalizationIsHomogeneous (k : Type u) [CommRing k] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationIsHomogeneous k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousMonomialDenominator k :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.homogeneousMonomialDenominator_of_existsHomogeneousBaseChart k (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.homogeneousLocalizationFraction k) hG (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupGeneratorChart k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.gradedNormalizedBlowupDenominator_of_homogeneousLocalizationFraction k (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.homogeneousLocalizationFraction k)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.existsHomogeneousBaseChart k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.existsGradedFractionOfBaseIn_of_normalizationIsHomogeneous (k : Type u) [CommRing k] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationIsHomogeneous k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsGradedFractionOfBaseIn k := by
  classical
  intro K K' _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hstd cB R hR h1 hA h hh
  by_cases hex : ∃ l₀, h ∈ X'.F.G.pc l₀
  · obtain ⟨l₀, hl₀⟩ := hex
    obtain ⟨a, ha, s, hs, hsM, he, ls, h1', h2'⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.homogeneousMonomialDenominator_of_normalizationIsHomogeneous k hG K K' p F₀ N X' V O Vp hstd cB R hR h1 hA h hh l₀ hl₀
    refine ⟨a, ha, s, hs, hsM, he, fun l' hl' => ?_⟩
    by_cases h0 : h = 0
    · have hs0 : s ≠ 0 := hsM.2.1
      have ha0 : a = 0 := by
        rw [h0, eq_comm, div_eq_zero_iff] at he
        exact he.resolve_right hs0
      exact ⟨ls, by rw [ha0]; exact Submodule.zero_mem _, h2'⟩
    · have : l' = l₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.eq_of_mem_piece_of_mem_piece X'.F.G h0 hl' hl₀
      subst this
      exact ⟨ls, h1', h2'⟩
  · obtain ⟨a, ha, s, hs, hsM, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.monomialDenominator k K K' p F₀ N X' V O Vp hstd cB R hR h1 hA h hh
    exact ⟨a, ha, s, hs, hsM, he, fun l' hl' => (hex ⟨l', hl'⟩).elim⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousNormalization
