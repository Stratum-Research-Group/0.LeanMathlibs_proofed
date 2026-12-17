import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.HomogeneousFractionsAndCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.InhomogeneousFractionsIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.FirstCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousMonomialDenominator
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
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

universe u

namespace denh
end denh

variable (k : Type u) [CommRing k]

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsHomogeneousFraction_of_gradedNormalizedBlowupDenominator (_hC : HomogeneousLocalizationFraction k) (hG : NormalizationIsHomogeneous k) (hR : NormalizedBlowupGeneratorChart k) (hS : GradedNormalizedBlowupDenominator k) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ExistsHomogeneousChartOfProdAffineSpace k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ExistsHomogeneousFractionWithBoundaryDenominator k := by
  intro K K' _ _ _ _ _ _ p _ m t F₀ N l X' V O _ _ _ Vp hstd cB R hRV _ hcB h hh l' hl'
  obtain ⟨-, -, -, W, ⟨J, hJq, rfl⟩, hVW⟩ := hstd
  obtain ⟨R1, hR1X, j1, hj1, hj10, B1, hB1, hRB1, hdom1⟩ := hVW.1 hRV
  subst hB1
  obtain ⟨I, hIi, hIinv, hImono, hXo⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R0, hR0, i, hi, hi0, B0, hB0, hR1B0, hdom0⟩ := hXo.1 hR1X
  subst hB0
  have hloc : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R := isLocalSubalgebra_of_mem_spec hRB1
  have hπR : pullback X'.F.X X'.F.π R ⊆ R := TrivialSeminorm.spanIn_subset (by
    rintro f ⟨R', hR', hd, hf⟩
    exact hd.1 (TrivialSeminorm.boundaryIdeal_subset X'.F hR' hf))
  have hdomR0 : Dominates R R0 := ⟨hdom0.1.trans hdom1.1, hdom0.2.trans hdom1.2⟩
  have hj1M := secondCenterGeneratorMonomial k K K' F₀.toEquivariantBoundaryVariety X' J R R1 hloc hJq hR1X hdom1 j1 hj1 hj10 (le_and_div_mem_of_mem_spec_normalization hRB1).2
  have hiM := firstCenterGeneratorMonomial k K K' F₀.toEquivariantBoundaryVariety X' I R R1 R0 hloc hIi hImono hR1X hR0 hdom1 hdom0 i hi hi0 (le_and_div_mem_of_mem_spec_normalization hR1B0).2
  have hMmul : ∀ a ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, ∀ b ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R,
      a * b ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R := fun a ha b hb => mul_mem_boundaryMonoid ha hb
  have hM0 : ∀ a ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, a ≠ 0 := fun a ha => ha.2.1
  obtain ⟨A0', hA0c, hA0inv, hA0sub, hR0A, hA0D⟩ := hB K K' p F₀.toEquivariantBoundaryVariety X' cB R R0 hloc hcB hR0 hdomR0
  have hlev0 : ∀ x ∈ A0', ∀ l', x ∈ X'.F.G.pc l' → IsHomogeneousFraction X'.F.G
      (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v)) (boundaryMonoid (pullback X'.F.X X'.F.π) R)
      x l' := by
    intro x hx l' hl'
    obtain ⟨a, ha, s, hs, hsU, e, ls, ha', hs'⟩ := hA0D x hx l' hl'
    exact ⟨a, ha, s, hs, mem_boundaryMonoid_of_isUnitIn hπR hsU, e, ls, ha', hs'⟩
  obtain ⟨S, hSA, hShom, hSI⟩ := hIinv A0' hA0c hA0inv hA0sub
  have hA0R0 := TrivialSeminorm.le_of_mem_spec hR0A
  obtain ⟨q, hq, e0⟩ := id hR0A
  rw [hSI R0 hR0A, e0] at hR1B0 hi
  obtain ⟨g, hg, hg0, hgU, hR1g⟩ := hR K' A0' q S i R1 hq hA0c.2.2 hSA hi hi0 hR1B0
  have hgM : g ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R := by
    have := mul_mem_boundaryMonoid hiM (mem_boundaryMonoid_of_isUnitIn hπR (isUnitIn_of_le hdom1.1 hgU))
    rwa [mul_div_cancel_of_ne_zero hi0] at this
  have hlev1 := isHomogeneousFraction_of_mem_spec_normalizedBlowup hG hS X' hA0c.2.2 hA0inv hSA hShom hg hg0 hR1g hMmul hM0
    (fun y hy m hu => mem_boundaryMonoid_of_isUnitIn_div_pow m hgM (hdom1.1 (hdom0.1 (hA0R0 hy))) (ne_zero_of_isUnitIn_div hu)
      (isUnitIn_of_le hdom1.1 hu)) hlev0
  obtain ⟨A1, hA1c, hA1inv, hR1A1, hA1sub⟩ := X'.F.inv R1 hR1X
  obtain ⟨S', hS'A, hS'hom, hS'J⟩ := hJq.2.1 A1 hA1c hA1inv hA1sub
  have hA1R1 := TrivialSeminorm.le_of_mem_spec hR1A1
  obtain ⟨q1, hq1, e1⟩ := id hR1A1
  rw [hS'J R1 hR1A1, e1] at hj1 hRB1
  obtain ⟨g', hg', hg'0, hg'U, hRg'⟩ := hR K' A1 q1 S' j1 R hq1 hA1c.2.2 hS'A hj1 hj10 hRB1
  have hg'M : g' ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R := by
    have := mul_mem_boundaryMonoid hj1M (mem_boundaryMonoid_of_isUnitIn hπR hg'U)
    rwa [mul_div_cancel_of_ne_zero hj10] at this
  exact isHomogeneousFraction_of_mem_spec_normalizedBlowup hG hS X' hA1c.2.2 hA1inv hS'A hS'hom hg' hg'0 hRg' hMmul hM0
    (fun y hy m hu => mem_boundaryMonoid_of_isUnitIn_div_pow m hg'M (hdom1.1 (hA1R1 hy)) (ne_zero_of_isUnitIn_div hu) hu)
    (fun x hx => hlev1 x (hA1R1 hx)) h hh l' hl'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
