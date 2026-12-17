import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildMembership
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_child_eq {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) {π₀ : N.constants}
    (hπ₀ : AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent)
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) :
    (N.piCoefficient * (F.getD l (1, 0)).1) ^ 2 * ∏ D' : Fin r, N.weightTwoCoefficients D' ^ (-((N.piExponent + (F.getD l (1, 0)).2) D')) =
      (π₀ : FractionRing A) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 := by
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have hw1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.weight_eq_zero_of_single_mem hI hI.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.1
  have hw2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.weight_eq_zero_of_single_mem hI hf.1 hf.2.fst
  have hd : ∀ D', N.weightTwoCoefficients D' ≠ 0 ∨ (N.piExponent D' = 0 ∧ (F.getD l (1, 0)).2 D' = 0) := by
    intro D'
    rcases _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ne_zero_or_eq_zero hI hw1 D' with h | h
    · exact Or.inl h
    · by_cases hD' : D' ∈ Dset
      · exact Or.inl (hI.2.2.2.2.2.2.2.2.2.2.2.2.1 D' hD').1
      · exact Or.inr ⟨h, hw2 D' hD'⟩
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_mul N.piCoefficient (F.getD l (1, 0)).1 N.piExponent (F.getD l (1, 0)).2 hd
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm at h1 hπ₀
  have e1 := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) h1
  have e2 := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) hπ₀
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at e1 e2
  rw [e1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl, e2]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.mem_contraction_child_divisor_self {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {F : List (FractionRing A × (Fin r → ℤ))} {l : ℕ}
    (hC' : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart)
    (hCX : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants,
      AddMonoidAlgebra.single 0 x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D)) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (N.piCoefficient * (F.getD l (1, 0)).1)
        (N.piExponent + (F.getD l (1, 0)).2)).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hCX) := by
  ext y
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap _ hC', Ideal.mem_comap]
  show _ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D _) (if D = D then _ else _) ↔ _
  rw [if_pos rfl, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_divisorContraction_eq_comap]
  exact Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.mem_contraction_child_divisor_of_ne {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D D' : Fin r} (hD' : D' ≠ D) {F : List (FractionRing A × (Fin r → ℤ))}
    {l : ℕ} (hC' : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart)
    (hCX : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants,
      AddMonoidAlgebra.single 0 x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D')) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (F.getD l (1, 0)).1
          (F.getD l (1, 0)).2 (N.divisorGenerators D'))).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hCX) := by
  ext y
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap _ hC', Ideal.mem_comap]
  show _ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D _) (if D' = D then _ else _) ↔ _
  rw [if_neg hD', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_contraction_eq_comap]
  exact Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.contraction_le_iff_of_ne {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set _))
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2))
    (hCX : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set _))
    {D' : Fin r} (hD' : D' ∉ Dset) (Q' : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [hQ : Q'.IsPrime]
    (g' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) (hg' : (g' : FractionRing A) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) (hgQ : g' ∉ Q') :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D')).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx)) ≤
        Q'.comap (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l)) ↔
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (F.getD l (1, 0)).1
          (F.getD l (1, 0)).2 (N.divisorGenerators D'))).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCX hx)) ≤ Q' := by
  set X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 with hXdef
  have hRX : N.chart ≤ X := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have hgX : AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 ∈ X := hRX hf.2.fst
  have htX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 ∈ X := hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.weight_eq_zero_of_single_mem hI hf.1 hf.2.fst))
  have hgg : AddMonoidAlgebra.single 0 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) =
      AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl]
  constructor
  · intro hJ y hy
    rw [Ideal.mem_comap] at hy
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.exists_pow_mul_mem_span_of_strictTransformSet hgX _ _ hy
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero_apply] at hM
    have hyM : AddMonoidAlgebra.single 0 ((y : FractionRing A) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) ^ M) ∈
        Submodule.span X {w | w ∈ N.divisorGenerators D' ∧ w ∈ X} := by
      have e : AddMonoidAlgebra.single 0 ((y : FractionRing A) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) ^ M) =
          (AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 ^ M * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 ^ M) *
            (AddMonoidAlgebra.single 0 (y : FractionRing A) *
              AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 ^ M) := by
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_single_zero, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_single_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_single_zero, hgg]; ring
      rw [e]
      exact Submodule.smul_mem _ (⟨_, X.mul_mem (X.pow_mem hgX M) (X.pow_mem htX M)⟩ : X) hM
    obtain ⟨q, hq, hqe⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.mem_span_degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) hRX hX hI hC hCX hD' Q' hJ _ hyM 1 X.one_mem
    rw [one_mul] at hqe
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component at hqe
    rw [coeff_single, Finsupp.single_eq_same] at hqe
    have e2 := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) hqe
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at e2
    have hyq : y * g' ^ M = q := Subtype.ext (by
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hg']; exact e2)
    rcases hQ.mem_or_mem (hyq ▸ hq) with h | h
    · exact h
    · exact absurd (hQ.mem_of_pow_mem _ h) hgQ
  · intro hJ' x hx
    rw [Ideal.mem_comap] at hx ⊢
    apply hJ'
    rw [Ideal.mem_comap]
    apply Ideal.subset_span
    refine ⟨hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC x.2), 0, AddMonoidAlgebra.single 0 (x : FractionRing A),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span hRX _ _ hx, ?_⟩
    rw [pow_zero, mul_one]; rfl

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildMembership
