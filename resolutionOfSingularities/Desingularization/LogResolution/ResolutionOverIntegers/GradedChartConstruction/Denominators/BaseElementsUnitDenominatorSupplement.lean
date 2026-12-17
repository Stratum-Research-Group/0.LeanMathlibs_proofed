import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominatorSupplement
section

universe u

section

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {S R : Subalgebra k L}

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.baseElementsUnitDenominator_of_separatedDominatedUnique {k : Type u} [CommRing k] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SeparatedDominatedUnique k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseElementsUnitDenominator k := by
  intro K K' _ _ _ _ _ _ p _ F₀ l X' cB R R0 hloc hcB hR0 hdom
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.isLocalRing_of_isUnitIn_add hloc
  obtain ⟨A', -, hA'X, Q, hQ, rfl⟩ := hR0
  set A0 := Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) with hA0
  have hR0R := hdom.1
  have hA'R : ∀ a ∈ A', algebraMap K K' a ∈ R := fun a ha =>
    hR0R (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))))
  have hvR : ∀ i, X'.v i ∈ R := fun i =>
    hR0R (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  have hA0R : A0 ≤ R := by
    rw [hA0, Algebra.adjoin_le_iff]
    rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact hcB a ha
    · exact hvR i
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal A' R hA'R) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt cB.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal cB.A R hcB) :=
    hS K F₀.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R) _ _ F₀.var (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapBase_isUnitIn_or_of_isUnitIn_add hloc)
      (hA'X ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal_isPrime A' R hA'R, rfl⟩) (cB.sub ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal_isPrime cB.A R hcB, rfl⟩)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.dominates_localizationAt_comapMaximalIdeal A' R hA'R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.dominates_localizationAt_comapMaximalIdeal cB.A R hcB)
  have hA'D : ∀ a ∈ A', algebraMap K K' a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.fractionsWithDenominatorIn (A0 : Set K') {y | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y} := by
    intro a ha
    have h1 : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt cB.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal cB.A R hcB) := heq ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt A' _ ha
    obtain ⟨α, τ, hτ, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal_isPrime cB.A R hcB)).1 h1
    refine ⟨algebraMap K K' α, Algebra.subset_adjoin (Or.inl ⟨α, α.2, rfl⟩),
      algebraMap K K' τ, Algebra.subset_adjoin (Or.inl ⟨τ, τ.2, rfl⟩), _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.not_mem_comapMaximalIdeal_iff.1 hτ, ?_⟩
    rw [e, map_div₀]
  have hA0'D : ∀ x ∈ Algebra.adjoin k (((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') A' : Subalgebra k K') : Set K') ∪ Set.range X'.v), x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.fractionsWithDenominatorIn (A0 : Set K') {y | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y} := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.mem_fractionsWithDenominatorIn_of_mem_adjoin hA0R
    rintro x (hx | ⟨i, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hA'D a ha
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.mem_fractionsWithDenominatorIn_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff hQ).1 hx
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (b : K') := by
    obtain ⟨h1, h2, h3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_localizationAt hb
    exact ⟨hR0R h1, h2, hR0R h3⟩
  rw [div_eq_mul_inv]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.mul_mem_fractionsWithDenominatorIn hA0R (hA0'D _ a.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.inv_mem_fractionsWithDenominatorIn hA0R (hA0'D _ b.2) hbU)

section

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominatorSupplement
