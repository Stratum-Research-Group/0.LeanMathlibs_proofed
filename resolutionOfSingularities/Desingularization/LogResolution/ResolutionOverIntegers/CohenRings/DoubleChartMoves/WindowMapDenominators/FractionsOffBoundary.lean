import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.InhomogeneousFractionsIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SeparatedDominatedUnique
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BasePointFractions
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.FirstCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorAwayFromBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BoundaryDenominatorFractions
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
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BoundaryMonoidUnits end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BoundaryMonoidUnits

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

universe u

variable (k : Type u) [CommRing k]

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.exists_adjoin_div_mem_boundaryMonoid_of_integrallyClosed (hN : NormalizedBlowupDenominator k) (hL : IntegrallyClosedLocalization k) (hNo : IntegrallyClosedNormalization k) (hA : IntegrallyClosedAdjoinIndependent k)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.BasePointFractionsWithUnitDenominator k) (hJ : SecondCenterGeneratorMonomial k) (hI : FirstCenterGeneratorMonomial k) : ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  , Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N → ∀ (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R ∧ h = a / s := by
  intro K K' _ _ _ _ _ _ p _ m t F₀ N l X' V O _ _ _ Vp hstd cB R hRV hcB h hh
  obtain ⟨-, -, -, W, ⟨J, hJq, rfl⟩, hVW⟩ := hstd
  obtain ⟨R1, hR1X, j1, hj1, hj10, B1, hB1, hRB1, hdom1⟩ := hVW.1 hRV
  subst hB1
  obtain ⟨I, hIi, -, hImono, hXo⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R0, hR0, i, hi, hi0, B0, hB0, hR1B0, hdom0⟩ := hXo.1 hR1X
  subst hB0
  have hloc : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R := isLocalSubalgebra_of_mem_spec hRB1
  have hπR : pullback X'.F.X X'.F.π R ⊆ R := TrivialSeminorm.spanIn_subset (by
    rintro f ⟨R', hR', hd, hf⟩
    exact hd.1 (TrivialSeminorm.boundaryIdeal_subset X'.F hR' hf))
  have hICl1 : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k R1 := isIntegrallyClosedIn_of_mem_spec_normalization hL hNo hR1B0
  have hICl0 : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k R0 := by
    obtain ⟨A, hAc, -, hR0s⟩ := hR0
    obtain ⟨q, hq, e⟩ := hR0s
    rw [e]
    exact hL K' _ q hq (hA K K' A X'.v X'.indep X'.gen hAc.2.2)
  have hIR0 : I R0 ⊆ R0 := by
    rw [hImono R0 hR0]
    exact TrivialSeminorm.spanIn_subset (fun x hx => hx.2.1)
  have hJR1 : J R1 ⊆ R1 := by
    obtain ⟨A, hAc, hsub, hR1A⟩ := TrivialSeminorm.exists_isNormalAffineChart_of_mem_space X'.F hR1X
    obtain ⟨S, -, hSA, -, hS⟩ := hJq.1 A hAc hsub
    rw [hS R1 hR1A]
    exact TrivialSeminorm.spanIn_subset (hSA.trans (TrivialSeminorm.le_of_mem_spec hR1A))
  have hdomR0 : Dominates R R0 := ⟨hdom0.1.trans hdom1.1, hdom0.2.trans hdom1.2⟩
  have hj1M := hJ K K' F₀.toEquivariantBoundaryVariety X' J R R1 hloc hJq hR1X hdom1 j1 hj1 hj10 (le_and_div_mem_of_mem_spec_normalization hRB1).2
  have hiM := hI K K' F₀.toEquivariantBoundaryVariety X' I R R1 R0 hloc hIi hImono hR1X hR0 hdom1 hdom0 i hi hi0 (le_and_div_mem_of_mem_spec_normalization hR1B0).2
  have hdiv : ∀ x ∈ fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) :
      Set K') (boundaryMonoid (pullback X'.F.X X'.F.π) R), ∀ y ∈ fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪
      Set.range X'.v) : Set K') (boundaryMonoid (pullback X'.F.X X'.F.π) R), y ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R →
      x / y ∈ fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) : Set K')
        (boundaryMonoid (pullback X'.F.X X'.F.π) R) := fun x hx y hy hyM =>
    div_mem_fractionsWithDenominatorIn (fun a ha b hb => mul_mem_boundaryMonoid ha hb) (fun a ha => ha.2.1) hx hy hyM
  have hR0D : (R0 : Set K') ⊆ fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) :
      Set K') (boundaryMonoid (pullback X'.F.X X'.F.π) R) := by
    intro x hx
    obtain ⟨a, ha, s, hs, hsU, e⟩ := hB K K' p F₀.toEquivariantBoundaryVariety X' cB R R0 hloc hcB hR0 hdomR0 hx
    exact ⟨a, ha, s, hs, mem_boundaryMonoid_of_isUnitIn hπR hsU, e⟩
  have hR1D := subset_of_mem_spec_normalizedBlowup hN hICl0 hi hi0 hIR0 hR1B0 hdom1.1 hiM hR0D hdiv
  have hRSubset := subset_of_mem_spec_normalizedBlowup hN hICl1 hj1 hj10 hJR1 hRB1 le_rfl hj1M hR1D hdiv
  obtain ⟨a, ha, s, hs, hsM, e⟩ := hRSubset hh
  exact ⟨a, ha, s, hs, hsM, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.exists_adjoin_div_mem_boundaryMonoid : ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  , Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N → ∀ (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R ∧ h = a / s :=
  exists_adjoin_div_mem_boundaryMonoid_of_integrallyClosed k (normalizedBlowupDenominator k) (integrallyClosedLocalization k) (integrallyClosedNormalization k) (integrallyClosedAdjoinIndependent k) (basePointFractionsWithUnitDenominator_of_separatedDominatedUnique (separatedDominatedUnique k)) (secondCenterGeneratorMonomial k) (firstCenterGeneratorMonomial k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsFractionOffBoundary [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {e m : ℕ}
    (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsFractionOffBoundary k p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hstd cB R hRV h1 hcB h hh
  obtain ⟨a, ha, s, hs, hsM, e⟩ := exists_adjoin_div_mem_boundaryMonoid k K K' p t F₀ N X' V O Vp hstd cB R hRV hcB h hh
  exact ⟨a, ha, s, hs, Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BoundaryMonoidUnits.isUnitIn_of_mem_boundaryMonoid_of_one_mem k hsM h1, e⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
