import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLowerPrime
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildContractionMembership
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_strictTransformSet_of_mem_idealOfSet {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hg : AddMonoidAlgebra.single n c ∈ X)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : X} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X c n G)) : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X c n G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨X.zero_mem, 0, 0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨-, N, y, hy, he⟩ := ha
    obtain ⟨-, N', y', hy', he'⟩ := hb
    refine ⟨(a + b).2, N + N', (⟨_, X.pow_mem hg N'⟩ : X) • y + (⟨_, X.pow_mem hg N⟩ : X) • y',
      Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hy'), ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.smul_def, smul_eq_mul]
    rw [← he, ← he', pow_add]; ring
  | smul a b _ hb =>
    obtain ⟨-, N, y, hy, he⟩ := hb
    refine ⟨(a • b).2, N, a • y, Submodule.smul_mem _ _ hy, ?_⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.smul_def]
    rw [← he]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_span_of_mem_idealOfSet {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {w : R} (hw : w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G) :
    (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span X {z | z ∈ G ∧ z ∈ X} := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨hy, hRX y.2⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have := Submodule.smul_mem _ (⟨a, hRX a.2⟩ : X) hb
    simpa [Subalgebra.smul_def, smul_eq_mul] using this

end

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_self (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (N.piCoefficient * (F.getD l (1, 0)).1) (N.piExponent + (F.getD l (1, 0)).2) := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_of_ne (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) {D' : Fin r}
    (h : D' ≠ D) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
        (N.divisorGenerators D')) := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode, h]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_contraction_contraction_iff (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    (hC' : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart)
    (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) :
    y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) G)) ↔
      (⟨AddMonoidAlgebra.single 0 (y : FractionRing A), (hC' y.1 y.2).1⟩ :
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) G := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap _ hC', Ideal.mem_comap]
  change _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hC' y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D _ G) ↔ _
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_contraction_eq_comap]
  exact Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_contraction_divisorContraction_iff (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    (hC' : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart)
    (c : FractionRing A) (n : Fin r → ℤ) (y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) :
    y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) c n)) ↔
      (⟨AddMonoidAlgebra.single 0 (y : FractionRing A), (hC' y.1 y.2).1⟩ :
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) c n := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap _ hC', Ideal.mem_comap]
  change _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hC' y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D _ c n) ↔ _
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_divisorContraction_eq_comap]
  exact Iff.rfl

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildContractionMembership
