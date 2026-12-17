import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartDenominators
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembershipCriteria
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private noncomputable abbrev adjoinedChart {mc : ℕ} (cc : Fin mc → K) (b : K) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse b) '' Set.range cc)

private theorem chart_eq_integralClosure {mc : ℕ} (cc : Fin mc → K) (b : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b = _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (adjoinedChart (A := A) cc b) := rfl

variable {mc : ℕ} (cc : Fin mc → K)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mul_inverse_mem_chart (b : K) (j : Fin mc) : cc j * Ring.inverse b ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b := by
  rw [chart_eq_integralClosure]
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mem_span (i : Fin mc) : cc i ∈ Submodule.span A (Set.range cc) :=
  Submodule.subset_span ⟨i, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart {b : K} (hb : b ∈ Submodule.span A (Set.range cc)) (b₀ : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀ := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mul_inverse_mem_chart cc b₀ j
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx a

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mul_ratio_eq_one {b b₀ : K} (hb : IsUnit b) (hb₀ : IsUnit b₀) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b₀ b = 1 := by
  have h1 := Ring.mul_inverse_cancel _ hb
  have h2 := Ring.mul_inverse_cancel _ hb₀
  calc _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b₀ b = (b * Ring.inverse b) * (b₀ * Ring.inverse b₀) := by
        unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio; ring
    _ = 1 := by rw [h1, h2, one_mul]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_chart_of_isIntegral (b : K) :
    ∀ x : K, IsIntegral (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b) x → x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_relIntegralClosure_of_isIntegral (D := adjoinedChart (A := A) cc b) (E := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b) (fun _ hy => hy) hx

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra {b b₀ : K} (hb : b ∈ Submodule.span A (Set.range cc)) (hbu : IsUnit b) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc hb b₀) := by
  rw [chart_eq_integralClosure cc b]
  apply _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure_le_awaySubalgebra _ _ _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_chart_of_isIntegral cc b₀)
  rw [Algebra.adjoin_le_iff]
  rintro x (⟨a, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
  · exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ _ (Subalgebra.algebraMap_mem _ a)
  · refine (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_awaySubalgebra _).2 ⟨1, ?_⟩
    have h1 := Ring.mul_inverse_cancel _ hbu
    have key : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ ^ 1 * (cc j * Ring.inverse b) = cc j * Ring.inverse b₀ := by
      rw [pow_one, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio]
      calc b * Ring.inverse b₀ * (cc j * Ring.inverse b)
            = (b * Ring.inverse b) * (cc j * Ring.inverse b₀) := by ring
        _ = _ := by rw [h1, one_mul]
    rw [key]
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generator_mul_inverse_mem_chart cc b₀ j

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.adjoin_chart_union_eq_awaySubalgebra {b b₀ : K} (hb : b ∈ Submodule.span A (Set.range cc))
    (hb₀ : b₀ ∈ Submodule.span A (Set.range cc)) (hbu : IsUnit b) (hb₀u : IsUnit b₀) :
    Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀ : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K)) =
      _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc hb b₀) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    exact Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ _ hx) (fun x hx => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_le_awaySubalgebra cc hb hbu hx)
  · intro y hy
    obtain ⟨n, hn⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_awaySubalgebra _).1 hy
    have hy' : y = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b₀ b ^ n * (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ ^ n * y) := by
      rw [← mul_assoc, ← mul_pow, mul_comm (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b₀ b), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mul_ratio_eq_one hbu hb₀u, one_pow, one_mul]
    rw [hy']
    have h1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b₀ b ∈
        Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀ : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K)) :=
      Algebra.subset_adjoin (Set.mem_union_right _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc hb₀ b))
    have h2 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio b b₀ ^ n * y ∈
        Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₀ : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K)) :=
      Algebra.subset_adjoin (Set.mem_union_left _ hn)
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.adjoin_charts_eq_awaySubalgebra : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.AdjoinBlowupChartsEqDenominator.{u} := fun _ _ _ _ _ _ cc _ _ hb hb₀ hbu hb₀u _ =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.adjoin_chart_union_eq_awaySubalgebra cc hb hb₀ hbu hb₀u

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembershipCriteria
