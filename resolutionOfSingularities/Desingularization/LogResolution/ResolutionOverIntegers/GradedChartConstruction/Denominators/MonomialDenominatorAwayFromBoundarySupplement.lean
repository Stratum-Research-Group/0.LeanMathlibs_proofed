import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominatorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.FirstCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorAwayFromBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SeparatedDominatedUnique
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorAwayFromBoundarySupplement
section

universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.exists_eq_div_boundaryMonoid_of_normalizedBlowupDenominator (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizedBlowupDenominator k) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IntegrallyClosedLocalization k) (hNo : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IntegrallyClosedNormalization k) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IntegrallyClosedAdjoinIndependent k)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseElementsUnitDenominator k) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SecondCenterGeneratorMonomial k) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.FirstCenterGeneratorMonomial k) : ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N → ∀ (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R ∧ h = a / s := by
  intro K K' _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hstd cB R hRV hcB h hh
  obtain ⟨-, -, -, W, ⟨J, hJq, rfl⟩, hVW⟩ := hstd
  obtain ⟨R1, hR1X, j1, hj1, hj10, B1, hB1, hRB1, hdom1⟩ := hVW.1 hRV
  subst hB1
  obtain ⟨I, hIi, -, hImono, hXo⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R0, hR0, i, hi, hi0, B0, hB0, hR1B0, hdom0⟩ := hXo.1 hR1X
  subst hB0
  have hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.isLocalSubalgebra_of_mem_spec hRB1
  have hπR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R ⊆ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.spanIn_subset (by
    rintro f ⟨R', hR', hd, hf⟩
    exact hd.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.boundaryIdeal_subset X'.F hR' hf))
  have hICl1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k R1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.isIntegrallyClosedIn_of_mem_spec_normalization hL hNo hR1B0
  have hICl0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k R0 := by
    obtain ⟨A, hAc, -, hR0s⟩ := hR0
    obtain ⟨q, hq, e⟩ := hR0s
    rw [e]
    exact hL K' _ q hq (hA K K' A X'.v X'.indep X'.gen hAc.2.2)
  have hIR0 : I R0 ⊆ R0 := by
    rw [hImono R0 hR0]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.spanIn_subset (fun x hx => hx.2.1)
  have hJR1 : J R1 ⊆ R1 := by
    obtain ⟨A, hAc, hsub, hR1A⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.exists_isNormalAffineChart_of_mem_space X'.F hR1X
    obtain ⟨S, -, hSA, -, hS⟩ := hJq.1 A hAc hsub
    rw [hS R1 hR1A]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.spanIn_subset (hSA.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hR1A))
  have hdomR0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0 := ⟨hdom0.1.trans hdom1.1, hdom0.2.trans hdom1.2⟩
  have hj1M := hJ K K' F₀ X' J R R1 hloc hJq hR1X hdom1 j1 hj1 hj10 (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.le_and_div_mem_of_mem_spec_normalization hRB1).2
  have hiM := hI K K' F₀ X' I R R1 R0 hloc hIi hImono hR1X hR0 hdom1 hdom0 i hi hi0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.le_and_div_mem_of_mem_spec_normalization hR1B0).2
  have hdiv : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) :
      Set K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R), ∀ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪
      Set.range X'.v) : Set K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R), y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R →
      x / y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) : Set K')
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R) := fun x hx y hy hyM =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.div_mem_fractionsWithDenominatorIn (fun a ha b hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mul_mem_boundaryMonoid ha hb) (fun a ha => ha.2.1) hx hy hyM
  have hR0D : (R0 : Set K') ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.fractionsWithDenominatorIn (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) :
      Set K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R) := by
    intro x hx
    obtain ⟨a, ha, s, hs, hsU, e⟩ := hB K K' p F₀ X' cB R R0 hloc hcB hR0 hdomR0 hx
    exact ⟨a, ha, s, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn hπR hsU, e⟩
  have hR1D := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.subset_of_mem_spec_normalizedBlowup hN hICl0 hi hi0 hIR0 hR1B0 hdom1.1 hiM hR0D hdiv
  have hRD := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.subset_of_mem_spec_normalizedBlowup hN hICl1 hj1 hj10 hJR1 hRB1 le_rfl hj1M hR1D hdiv
  obtain ⟨a, ha, s, hs, hsM, e⟩ := hRD hh
  exact ⟨a, ha, s, hs, hsM, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.exists_eq_div_boundaryMonoid : ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N → ∀ (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R ∧ h = a / s :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.exists_eq_div_boundaryMonoid_of_normalizedBlowupDenominator k (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupDenominator k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.integrallyClosedLocalization k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.integrallyClosedNormalization k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.integrallyClosedAdjoinIndependent k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.baseElementsUnitDenominator_of_separatedDominatedUnique (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.separatedDominatedUnique k)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.secondCenterGeneratorMonomial k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.firstCenterGeneratorMonomial k)

section

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.monomialDenominator_away_from_boundary : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsFractionOffBoundary k := by
  intro K K' _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hstd cB R hRV h1 hcB h hh
  obtain ⟨a, ha, s, hs, hsM, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.exists_eq_div_boundaryMonoid k K K' p F₀ N X' V O Vp hstd cB R hRV hcB h hh
  exact ⟨a, ha, s, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BoundaryMonoidUnits.isUnitIn_of_mem_boundaryMonoid_of_one_mem k hsM h1, e⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorAwayFromBoundarySupplement
