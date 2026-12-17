import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.BlowupCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BasePointFractions
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProdAffineSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.NormalizedBlowupPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BoundaryDenominatorFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChartDomination
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt} {l : ℕ}

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChartDomination.baseChartAdjoinVariables_le_of_dominates (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {R1 R0 : Subalgebra k K'}
    (hloc : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R1) (hA0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R1) (hR0 : R0 ∈ prodAffineSpace F₀.X X'.v)
    (hd : Dominates R1 R0) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R0 := by
  have := isLocalRing_of_isUnitIn_add hloc
  have hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ R1 := fun a ha => hA0 (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  obtain ⟨A', -, hA'X, Q, hQ, hR0e⟩ := hR0
  have hA'R0 : ∀ a ∈ A', algebraMap K K' a ∈ R0 := fun a ha => hR0e ▸
    Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)))
  have hA'R : ∀ a ∈ A', algebraMap K K' a ∈ R1 := fun a ha => hd.1 (hA'R0 a ha)
  have heq : localizationAt A' (comapMaximalIdeal A' R1 hA'R) = localizationAt cB.A (comapMaximalIdeal cB.A R1 hcB) :=
    BaseFractions.separatedDominatedUnique K F₀.X (comapBase (K := K) R1) _ _ F₀.var (comapBase_isUnitIn_or_of_isUnitIn_add hloc)
      (hA'X ⟨_, comapMaximalIdeal_isPrime A' R1 hA'R, rfl⟩) (cB.sub ⟨_, comapMaximalIdeal_isPrime cB.A R1 hcB, rfl⟩)
      (dominates_localizationAt_comapMaximalIdeal A' R1 hA'R) (dominates_localizationAt_comapMaximalIdeal cB.A R1 hcB)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables, Algebra.adjoin_le_iff]
  rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · have h1 : a ∈ localizationAt A' (comapMaximalIdeal A' R1 hA'R) := heq ▸ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt cB.A _ ha
    obtain ⟨α, τ, hτ, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff (comapMaximalIdeal_isPrime A' R1 hA'R)).1 h1
    have hτU : IsUnitIn R0 (algebraMap K K' τ) := isUnitIn_of_dominates hd (hA'R0 τ τ.2) (not_mem_comapMaximalIdeal_iff.1 hτ)
    rw [e, map_div₀, div_eq_mul_inv]
    exact R0.mul_mem (hA'R0 α α.2) hτU.2.2
  · exact hR0e ▸ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChartDomination


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChartDomination Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NormalizedBlowupDomination

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.normalizedBlowupChartAtCenter (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.ExistsNormalizedBlowupChartAtCenter k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ p _ mt tt F₀ l X' cB R1 hR1 hloc hA0
  have hloc' := isLocalSubalgebra_of_isUnitIn_or_one_sub R1 hloc
  obtain ⟨I, hIdl, -, hmono, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R0, hR0, j, hj, hj0, A, hAe, hR1A, hd⟩ := hopen.1 hR1
  have hA0R0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB ≤ R0 := baseChartAdjoinVariables_le_of_dominates X' cB hloc' hA0 hR0 hd
  obtain ⟨A', hA', hA'X, Q, hQ, hR0e⟩ := hR0
  have hR0t : R0 ∈ prodAffineSpace F₀.X X'.v := ⟨A', hA', hA'X, Q, hQ, hR0e⟩
  have hcB0 : ∀ a ∈ cB.A, algebraMap K K' a ∈ R0 := fun a ha => hA0R0 (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  have hlocR0 : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R0 := hR0e ▸ isLocalSubalgebra_localizationAt k _ Q hQ
  have hDF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.basePointFractionsWithUnitDenominator K K' p F₀.toEquivariantBoundaryVariety X' cB R0 R0 hlocR0 hcB0 hR0t (DominationUniqueness.dominates_refl R0)
  have hch := CubeBlowupPolynomialChart.isNormalAffineChart_polynomialChart hA' X'.indep X'.gen
  obtain ⟨S, hSf, -, -, hS⟩ := hIdl (CubeBlowupPolynomialChart.polynomialChart A' X'.v) hch (fun R hR => ⟨A', hA', hA'X, hR⟩)
  have hIR0 : I R0 = spanIn R0 S := hS R0 ⟨Q, hQ, hR0e⟩
  obtain ⟨F, hF⟩ := hSf.exists_finset_coe
  have hSI : (F : Set K') ⊆ I R0 := by
    rw [hF, hIR0]; exact fun x hx => Submodule.subset_span (R := R0) hx
  have hSubsetSpanBoundary : (F : Set K') ⊆ spanIn R0 (I R0 ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R0) := by
    rw [← hmono R0 hR0t]; exact hSI
  obtain ⟨T, hTM, hFT⟩ := exists_finset_subset_spanIn_of_subset R0 _ F hSubsetSpanBoundary
  have hIT : I R0 = spanIn R0 (T : Set K') := by
    have h1 : Submodule.span R0 S ≤ Submodule.span R0 (T : Set K') :=
      Submodule.span_le.2 (by rw [← hF]; exact hFT)
    have h2 : Submodule.span R0 (T : Set K') ≤ Submodule.span R0 S :=
      Submodule.span_le.2 (fun x hx => by
        have := (hTM hx).1; rw [hIR0] at this; exact this)
    rw [hIR0]
    exact congrArg (fun N : Submodule R0 K' => (N : Set K')) (le_antisymm h1 h2)
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hj0
    have : j ∈ spanIn R0 ((∅ : Finset K') : Set K') := hIT ▸ hj
    simpa [spanIn] using this
  obtain ⟨r, g, hg⟩ := exists_fin_range_eq_of_nonempty T hTne
  refine ⟨I, R0, r, g, j, hR0t, hd, hA0R0, hDF, fun i => ?_, by rw [hg]; exact hIT, hj, hj0, hAe ▸ hR1A⟩
  have : g i ∈ (T : Set K') := hg ▸ ⟨i, rfl⟩
  exact hTM this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
