import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionZeroPart
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceChartFormula
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt {α : Type*} (F : List α) (d : α) {l : ℕ} (hl : l < F.length) : F.getD l d ∈ F := by
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD (τ : Fin r → FractionRing A) (F : List (FractionRing A × (Fin r → ℤ))) {l : ℕ}
    (hl : l < F.length) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F).getD l 1 = (F.getD l (1, 0)).1 ^ 2 * ∏ D : Fin r, τ D ^ (-((F.getD l (1, 0)).2 D)) := by
  have hl' : l < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F).length := by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList, hl]
  rw [List.getD_eq_getElem _ _ hl', List.getD_eq_getElem _ _ hl]
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem (τ : Fin r → FractionRing A) (F : List (FractionRing A × (Fin r → ℤ))) {l : ℕ}
    (hl : l < F.length) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F).getD l 1 ∈ {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F} :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt _ _ (by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList, hl])

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.sq_mul_prod_ne_zero {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {Dset : Finset (Fin r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    {c : FractionRing A} {m : Fin r → ℤ} (hc : c ≠ 0) (hm : AddMonoidAlgebra.single m c ∈ N.chart) :
    c ^ 2 * ∏ D : Fin r, N.weightTwoCoefficients D ^ (-(m D)) ≠ 0 := by
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun D _ => ?_)
  by_cases hD : D ∈ Dset
  · exact zpow_ne_zero _ (hu D hD).1
  · rw [hw _ hm m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single m c) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hc) D hD, neg_zero, zpow_zero]
    exact one_ne_zero

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_ne_zero {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {Dset : Finset (Fin r)} {D : Fin r}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) {F : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 ≠ 0 := by
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.sq_mul_prod_ne_zero hI hf.1 hf.2.fst

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.iteratedInversionInvariant_child (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u}) {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)}
    (hD : D ∈ Dset) (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) {F : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).generatorSets (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piCoefficient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piExponent
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).weightTwoCoefficients (Dset.erase D) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators := by
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have H := h8 k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ hf.1 hf.2.fst hf.2.snd
  have H9 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.iteratedInversion_zeroPart k (FractionRing A) r _ (N.numGeneratorSets + 1) _ _ _ N.weightTwoCoefficients Dset _ D hD H.1 H.2
  have hz : (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (Fin.snoc (α := fun _ => Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
        (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
          (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 (N.generatorSets i))
        {AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1} i)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).generatorSets := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode]
    · simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode]
  rw [← hz]
  exact H9

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.hasFullConstantField_child {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField N.chart) (F : List (FractionRing A × (Fin r → ℤ)))
    (l : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart := by
  have hRX : N.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.hasFullConstantField_mono hF hRX
  intro x
  obtain ⟨a, ha, b, hb, hb0, he⟩ := h x
  refine ⟨a, ?_, b, ?_, hb0, he⟩
  · show a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D _)
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.degreeZeroPart_zeroPart]
    exact ha
  · show b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D _)
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.degreeZeroPart_zeroPart]
    exact hb

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.domainCondition_child {Dom : Subalgebra A (FractionRing A) → Prop}
    (hDom : ∀ (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 → g ∈ G →
      Dom C → Dom (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g))
    {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    (hN : Dom N.constants) {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ}
    (hl : l < F.length) : Dom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants :=
  hDom _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_ne_zero hI hF hl) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem _ _ hl) hN

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
