import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.FirstCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominatorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousMonomialDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousMonomialDenominatorSupplement
section

universe u

section

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ}

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {l : ℕ}

end

end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.homogeneousMonomialDenominator_of_existsHomogeneousBaseChart (_hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousLocalizationFraction k) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationIsHomogeneous k) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizedBlowupGeneratorChart k) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.GradedNormalizedBlowupDenominator k) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ExistsHomogeneousBaseChart k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousMonomialDenominator k := by
  intro K K' _ _ _ _ _ _ p _ F₀ N l X' V O _ _ _ Vp _ hstd cB R hRV _ hcB h hh l' hl'
  obtain ⟨-, -, -, W, ⟨J, hJq, rfl⟩, hVW⟩ := hstd
  obtain ⟨R1, hR1X, j1, hj1, hj10, B1, hB1, hRB1, hdom1⟩ := hVW.1 hRV
  subst hB1
  obtain ⟨I, hIi, hIinv, hImono, hXo⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R0, hR0, i, hi, hi0, B0, hB0, hR1B0, hdom0⟩ := hXo.1 hR1X
  subst hB0
  have hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra k R := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.isLocalSubalgebra_of_mem_spec hRB1
  have hπR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R ⊆ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.spanIn_subset (by
    rintro f ⟨R', hR', hd, hf⟩
    exact hd.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.boundaryIdeal_subset X'.F hR' hf))
  have hdomR0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0 := ⟨hdom0.1.trans hdom1.1, hdom0.2.trans hdom1.2⟩
  have hj1M := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.secondCenterGeneratorMonomial k K K' F₀ X' J R R1 hloc hJq hR1X hdom1 j1 hj1 hj10 (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.le_and_div_mem_of_mem_spec_normalization hRB1).2
  have hiM := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.firstCenterGeneratorMonomial k K K' F₀ X' I R R1 R0 hloc hIi hImono hR1X hR0 hdom1 hdom0 i hi hi0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.le_and_div_mem_of_mem_spec_normalization hR1B0).2
  have hMmul : ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R, ∀ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R,
      a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R := fun a ha b hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mul_mem_boundaryMonoid ha hb
  have hM0 : ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R, a ≠ 0 := fun a ha => ha.2.1
  obtain ⟨A0', hA0c, hA0inv, hA0sub, hR0A, hA0D⟩ := hB K K' p F₀ X' cB R R0 hloc hcB hR0 hdomR0
  have hlev0 : ∀ x ∈ A0', ∀ l', x ∈ X'.F.G.pc l' → _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.IsHomogeneousFraction X'.F.G
      (Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R)
      x l' := by
    intro x hx l' hl'
    obtain ⟨a, ha, s, hs, hsU, e, ls, ha', hs'⟩ := hA0D x hx l' hl'
    exact ⟨a, ha, s, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn hπR hsU, e, ls, ha', hs'⟩
  obtain ⟨S, hSA, hShom, hSI⟩ := hIinv A0' hA0c hA0inv hA0sub
  have hA0R0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hR0A
  obtain ⟨q, hq, e0⟩ := id hR0A
  rw [hSI R0 hR0A, e0] at hR1B0 hi
  obtain ⟨g, hg, hg0, hgU, hR1g⟩ := hR K' A0' q S i R1 hq hA0c.2.2 hSA hi hi0 hR1B0
  have hgM : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mul_mem_boundaryMonoid hiM (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn hπR (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.isUnitIn_of_le hdom1.1 hgU))
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.mul_div_cancel_of_ne_zero hi0] at this
  have hlev1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.isHomogeneousFraction_of_mem_spec_normalizedBlowup hG hS X' hA0c.2.2 hA0inv hSA hShom hg hg0 hR1g hMmul hM0
    (fun y hy m hu => _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn_div_pow m hgM (hdom1.1 (hdom0.1 (hA0R0 hy))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.ne_zero_of_isUnitIn_div hu)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.isUnitIn_of_le hdom1.1 hu)) hlev0
  obtain ⟨A1, hA1c, hA1inv, hR1A1, hA1sub⟩ := X'.F.inv R1 hR1X
  obtain ⟨S', hS'A, hS'hom, hS'J⟩ := hJq.2.1 A1 hA1c hA1inv hA1sub
  have hA1R1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hR1A1
  obtain ⟨q1, hq1, e1⟩ := id hR1A1
  rw [hS'J R1 hR1A1, e1] at hj1 hRB1
  obtain ⟨g', hg', hg'0, hg'U, hRg'⟩ := hR K' A1 q1 S' j1 R hq1 hA1c.2.2 hS'A hj1 hj10 hRB1
  have hg'M : g' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mul_mem_boundaryMonoid hj1M (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn hπR hg'U)
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.mul_div_cancel_of_ne_zero hj10] at this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.isHomogeneousFraction_of_mem_spec_normalizedBlowup hG hS X' hA1c.2.2 hA1inv hS'A hS'hom hg' hg'0 hRg' hMmul hM0
    (fun y hy m hu => _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn_div_pow m hg'M (hdom1.1 (hA1R1 hy)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDenominators.ne_zero_of_isUnitIn_div hu) hu)
    (fun x hx => hlev1 x (hA1R1 hx)) h hh l' hl'

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousMonomialDenominatorSupplement
