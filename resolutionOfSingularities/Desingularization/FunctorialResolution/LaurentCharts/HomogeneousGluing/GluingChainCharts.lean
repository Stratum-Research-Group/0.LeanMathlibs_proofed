import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingChainCharts
universe u

section

variable {A L : Type u} [CommRing A] [Field L] [Algebra A L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum {Z : Subalgebra A L} {ι : Type*} [Fintype ι] {v : ι → L} {x : L} :
    x ∈ Submodule.span Z (Set.range v) ↔ ∃ c : ι → L, (∀ i, c i ∈ Z) ∧ ∑ i, c i * v i = x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨fun i => c i, fun i => (c i).2, hc⟩
  · rintro ⟨c, hc, he⟩; exact ⟨fun i => ⟨c i, hc i⟩, he⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_eq_integralClosureSet (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (j : Fin C.chartCount) : ((C.chartAlgebra j : Subalgebra A L) : Set L) =
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ (Set.range (algebraMap A L) ∪
      (fun n => n * Ring.inverse (C.chartGenerator j)) '' Set.range C.chartGenerator)) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.coe_integralClosureOfBlowupAlgebra_eq (A := A) (Set.range (algebraMap A L)) (Set.range C.chartGenerator) (C.chartGenerator j)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.refinedChart_eq_integralClosureSet (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (j : Fin C.chartCount) (m : Fin (C.centerCount j)) : ((C.secondChartAlgebra j m : Subalgebra A L) : Set L) =
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ ((C.chartAlgebra j : Set L) ∪
      (fun n => n * Ring.inverse (C.centerGenerator j m)) '' Set.range (C.centerGenerator j))) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.coe_integralClosureOfBlowupAlgebra_eq (A := A) (C.chartAlgebra j : Set L) (Set.range (C.centerGenerator j)) (C.centerGenerator j m)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_chart_subset (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (j : Fin C.chartCount) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (C.chartAlgebra j : Set L) ⊆ C.chartAlgebra j := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_eq_integralClosureSet]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_idem _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.centre_ratio_mem_chart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (j a : Fin C.chartCount) : C.chartGenerator a * (C.chartGenerator j)⁻¹ ∈ C.chartAlgebra j := by
  change _ ∈ ((C.chartAlgebra j : Subalgebra A L) : Set L)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_eq_integralClosureSet]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr ⟨_, ⟨a, rfl⟩, by rw [Ring.inverse_eq_inv']⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.generator_ratio_mem_refinedChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (j : Fin C.chartCount) (m m' : Fin (C.centerCount j)) :
    C.centerGenerator j m' * (C.centerGenerator j m)⁻¹ ∈ C.secondChartAlgebra j m := by
  change _ ∈ ((C.secondChartAlgebra j m : Subalgebra A L) : Set L)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.refinedChart_eq_integralClosureSet]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr ⟨_, ⟨m', rfl⟩, by rw [Ring.inverse_eq_inv']⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_refinedChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (j : Fin C.chartCount) (m : Fin (C.centerCount j)) : (C.chartAlgebra j : Set L) ⊆ C.secondChartAlgebra j m :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfBlowupAlgebra (C.chartAlgebra j) _ _

structure _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (Rt : Set L) (W0 : L) : Prop where
  integrallyClosed : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Rt ⊆ Rt
  algebraMap_mem : ∀ a : A, algebraMap A L a ∈ Rt
  denominator_ne_zero : W0 ≠ 0
  denominator_mem_span : W0 ∈ Submodule.span A (Set.range C.chartGenerator)
  centre_ne_zero : ∀ i, C.chartGenerator i ≠ 0
  ratio_mem : ∀ i, C.chartGenerator i * W0⁻¹ ∈ Rt
  generator_mem_chart : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i
  generator_ne_zero : ∀ i l, C.centerGenerator i l ≠ 0
  span_generators_eq : ∀ i i', Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set L) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i)) =
    Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set L) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i'))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (Rt : Set L) (j : Fin C.chartCount) : Subalgebra A L := Algebra.adjoin A (Rt ∪ (C.chartAlgebra j : Set L))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (Rt : Set L) : Set L :=
  {y | y ∈ Rt ∧ ∀ i, y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i) (Set.range (C.centerGenerator i))}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L) (W0 : L) (M : ℕ) (p : Σ j : Fin C.chartCount, Fin (C.centerCount j)) : L :=
  (C.chartGenerator p.1 * W0⁻¹) ^ (M + 1) * C.centerGenerator p.1 p.2

section
variable {C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A L} {Rt : Set L} {W0 : L}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_sum_ratio_eq_one (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) : ∃ c : Fin C.chartCount → A, ∑ a, algebraMap A L (c a) * (C.chartGenerator a * W0⁻¹) = 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 H.denominator_mem_span
  refine ⟨c, ?_⟩
  have e : ∑ a, algebraMap A L (c a) * (C.chartGenerator a * W0⁻¹) = (∑ a, c a • C.chartGenerator a) * W0⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, mul_assoc]
  rw [e, hc, mul_inv_cancel₀ H.denominator_ne_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.denominator_mul_inv_mem_chart (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (j : Fin C.chartCount) : W0 * (C.chartGenerator j)⁻¹ ∈ C.chartAlgebra j := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 H.denominator_mem_span
  rw [← hc, Finset.sum_mul]
  refine (C.chartAlgebra j).sum_mem fun a _ => ?_
  rw [Algebra.smul_def, mul_assoc]
  exact (C.chartAlgebra j).mul_mem ((C.chartAlgebra j).algebraMap_mem _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.centre_ratio_mem_chart C j a)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.inv_ratio_eq (_H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (j : Fin C.chartCount) : (C.chartGenerator j * W0⁻¹)⁻¹ = W0 * (C.chartGenerator j)⁻¹ := by
  rw [mul_inv, inv_inv, mul_comm]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_integralClosureSet_insert (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (j : Fin C.chartCount) : (C.chartAlgebra j : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Rt ∪ {(C.chartGenerator j * W0⁻¹)⁻¹}) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_eq_integralClosureSet]
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ (Set.union_subset ?_ ?_))
  · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))
  · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    show C.chartGenerator a * Ring.inverse (C.chartGenerator j) ∈ _
    have e : C.chartGenerator a * Ring.inverse (C.chartGenerator j) = (C.chartGenerator a * W0⁻¹) * (C.chartGenerator j * W0⁻¹)⁻¹ := by
      rw [Ring.inverse_eq_inv', _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.inv_ratio_eq H, mul_assoc, ← mul_assoc W0⁻¹, inv_mul_cancel₀ H.denominator_ne_zero, one_mul]
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.ratio_mem a))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_chart (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (j : Fin C.chartCount) {x : L} (hx : x ∈ C.chartAlgebra j) :
    ∃ N : ℕ, (C.chartGenerator j * W0⁻¹) ^ N * x ∈ Rt :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv H.integrallyClosed (H.ratio_mem j) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_integralClosureSet_insert H j hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.base_subset_chartWithBase (j : Fin C.chartCount) : Rt ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt j := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_chartWithBase (j : Fin C.chartCount) : (C.chartAlgebra j : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt j := fun _ hx => Algebra.subset_adjoin (Or.inr hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_chartWithBase (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (j : Fin C.chartCount) {z : L} (hz : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt j) :
    ∃ N : ℕ, (C.chartGenerator j * W0⁻¹) ^ N * z ∈ Rt :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv H.integrallyClosed (H.ratio_mem j) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoin_subset_integralClosureSet (S := Rt ∪ {(C.chartGenerator j * W0⁻¹)⁻¹}) (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a)))
    (Set.union_subset (fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_integralClosureSet_insert H j)) hz)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_subalgebra_of_le {Z : Subalgebra A L} {r z : L} (hr : r ∈ Z) {N : ℕ} (h : r ^ N * z ∈ Z) (n : ℕ) (hn : N ≤ n) :
    r ^ n * z ∈ Z := by
  have e : r ^ n * z = r ^ (n - N) * (r ^ N * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
  rw [e]
  exact Z.mul_mem (Z.pow_mem hr _) h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_adjoin_charts (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (i j : Fin C.chartCount) {y : L} (hy : y ∈ Algebra.adjoin A ((C.chartAlgebra j : Set L) ∪ C.chartAlgebra i)) :
    ∃ N : ℕ, (C.chartGenerator j * W0⁻¹) ^ N * y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i := by
  have hr : C.chartGenerator j * W0⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.base_subset_chartWithBase i (H.ratio_mem j)
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_chart H j hx; exact ⟨N, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.base_subset_chartWithBase i hN⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_chartWithBase i hx⟩
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i).algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun N' hN' => ⟨N + N', ?_⟩
    rw [mul_add]
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i).add_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_subalgebra_of_le hr hN _ (Nat.le_add_right _ _)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_subalgebra_of_le hr hN' _ (Nat.le_add_left _ _))
  | mul x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun N' hN' => ⟨N + N', ?_⟩
    rw [show (C.chartGenerator j * W0⁻¹) ^ (N + N') * (x * y) = ((C.chartGenerator j * W0⁻¹) ^ N * x) * ((C.chartGenerator j * W0⁻¹) ^ N' * y) by
      rw [pow_add]; ring]
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i).mul_mem hN hN'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_span_of_mem {Z : Subalgebra A L} {S : Set L} {r y : L} (hr : r ∈ Z) (hy : y ∈ Submodule.span Z S) :
    r * y ∈ Submodule.span Z S :=
  Submodule.smul_mem _ (⟨r, hr⟩ : Z) hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_threshold_mem_gluedModule (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) : ∃ M : ℕ, ∀ j m n, M ≤ n → (C.chartGenerator j * W0⁻¹) ^ n * C.centerGenerator j m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule C Rt := by
  let P : ((Σ j : Fin C.chartCount, Fin (C.centerCount j)) × Fin C.chartCount) → ℕ → Prop := fun q n =>
    (C.chartGenerator q.1.1 * W0⁻¹) ^ n * C.centerGenerator q.1.1 q.1.2 ∈ Rt ∧
    (C.chartGenerator q.1.1 * W0⁻¹) ^ n * C.centerGenerator q.1.1 q.1.2 ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt q.2) (Set.range (C.centerGenerator q.2))
  have hmono : ∀ q n, P q n → P q (n + 1) := fun q n h =>
    ⟨by rw [pow_succ', mul_assoc]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset H.integrallyClosed (H.ratio_mem _) h.1,
      by rw [pow_succ', mul_assoc]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_span_of_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.base_subset_chartWithBase _ (H.ratio_mem _)) h.2⟩
  have hex : ∀ q, ∃ n, P q n := by
    rintro ⟨⟨j, m⟩, i⟩
    obtain ⟨N1, hN1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_chart H j (H.generator_mem_chart j m)
    have hm : C.centerGenerator j m ∈ Submodule.span (Algebra.adjoin A ((C.chartAlgebra j : Set L) ∪ C.chartAlgebra i)) (Set.range (C.centerGenerator i)) := by
      rw [← H.span_generators_eq j i]; exact Submodule.subset_span ⟨m, rfl⟩
    obtain ⟨c, hc, hs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum.1 hm
    choose Nf hNf using fun m' => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_adjoin_charts H i j (hc m')
    have hr : C.chartGenerator j * W0⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt i := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.base_subset_chartWithBase i (H.ratio_mem j)
    let N2 := Finset.univ.sup Nf
    refine ⟨N1 + N2, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_of_le H.integrallyClosed (H.ratio_mem j) hN1 _ (Nat.le_add_right _ _), ?_⟩
    rw [← hs, Finset.mul_sum]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum.2 ⟨fun m' => (C.chartGenerator j * W0⁻¹) ^ (N1 + N2) * c m', fun m' => ?_, ?_⟩
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_subalgebra_of_le hr (hNf m') _ (le_trans (Finset.le_sup (f := Nf) (Finset.mem_univ m')) (Nat.le_add_left _ _))
    · exact Finset.sum_congr rfl fun m' _ => by ring
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_uniform_bound P hmono hex
  exact ⟨M, fun j m n hn => ⟨(hM (⟨j, m⟩, j) n hn).1, fun i => (hM (⟨j, m⟩, i) n hn).2⟩⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_sum_eq_of_mem_gluedModule (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (M : ℕ) {x : L} (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule C Rt) :
    ∃ b : (Σ j : Fin C.chartCount, Fin (C.centerCount j)) → L, (∀ p, b p ∈ Rt) ∧ ∑ p, b p * _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M p = x := by
  choose z hz hs using fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum.1 (hx.2 i)
  let P : (Σ j : Fin C.chartCount, Fin (C.centerCount j)) → ℕ → Prop := fun q n => (C.chartGenerator q.1 * W0⁻¹) ^ n * z q.1 q.2 ∈ Rt
  obtain ⟨N0, hN0⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_uniform_bound P (fun q n h => by
      show (C.chartGenerator q.1 * W0⁻¹) ^ (n + 1) * z q.1 q.2 ∈ Rt
      rw [pow_succ', mul_assoc]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset H.integrallyClosed (H.ratio_mem _) h)
    (fun q => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_chartWithBase H q.1 (hz q.1 q.2))
  obtain ⟨c, hc⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_sum_ratio_eq_one H
  obtain ⟨a, ha, hsum⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_partition_of_unity (S := Rt) (fun i => C.chartGenerator i * W0⁻¹) (fun i => algebraMap A L (c i))
    (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (H.ratio_mem i)) (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (H.algebraMap_mem _)) hc (N0 + (M + 1))
  refine ⟨fun p => a p.1 * ((C.chartGenerator p.1 * W0⁻¹) ^ N0 * z p.1 p.2), fun p => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset H.integrallyClosed (H.integrallyClosed (ha p.1))
    (hN0 p N0 le_rfl), ?_⟩
  rw [Fintype.sum_sigma]
  have e : ∀ i, ∑ m : Fin (C.centerCount i), a i * ((C.chartGenerator i * W0⁻¹) ^ N0 * z i m) * _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨i, m⟩ =
      a i * (C.chartGenerator i * W0⁻¹) ^ (N0 + (M + 1)) * x := fun i => by
    rw [← hs i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator]; ring
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [← Finset.sum_mul, hsum, one_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mul_mem_gluedModule (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) {ι : Type*} [Fintype ι] (G b : ι → L) (hG : ∀ p, G p ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule C Rt)
    (hb : ∀ p, b p ∈ Rt) : ∑ p, b p * G p ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule C Rt :=
  ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mem_of_integralClosureSet_subset H.integrallyClosed _ _ fun p _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset H.integrallyClosed (hb p) (hG p).1,
    fun i => Submodule.sum_mem _ fun p _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_span_of_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.base_subset_chartWithBase i (hb p)) ((hG p).2 i)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.ratio_ne_zero (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) (j : Fin C.chartCount) : C.chartGenerator j * W0⁻¹ ≠ 0 :=
  mul_ne_zero (H.centre_ne_zero j) (inv_ne_zero H.denominator_ne_zero)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mul_inv_pow_succ_eq {r n : L} (hr : r ≠ 0) (hn : n ≠ 0) (M : ℕ) : r ^ M * n * (r ^ (M + 1) * n)⁻¹ = r⁻¹ := by
  have h : r ^ (M + 1) * n = (r ^ M * n) * r := by ring
  rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ hr) hn), one_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_succ_mul_mul_inv_eq {r n n' : L} (hr : r ≠ 0) (M : ℕ) : r ^ (M + 1) * n' * (r ^ (M + 1) * n)⁻¹ = n' * n⁻¹ := by
  rw [mul_inv, show r ^ (M + 1) * n' * ((r ^ (M + 1))⁻¹ * n⁻¹) = (r ^ (M + 1) * (r ^ (M + 1))⁻¹) * (n' * n⁻¹) by ring,
    mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mul_inv_pow_succ_eq {r n n' z : L} (M : ℕ) : z * n' * (r ^ (M + 1) * n)⁻¹ = z * (n' * n⁻¹) * r⁻¹ ^ (M + 1) := by
  rw [mul_inv, inv_pow]; ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.refinedChart_eq_adjoin (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) {M : ℕ}
    (hM : ∀ j m n, M ≤ n → (C.chartGenerator j * W0⁻¹) ^ n * C.centerGenerator j m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule C Rt) (j : Fin C.chartCount) (m : Fin (C.centerCount j))
    {g : L} (T : Set L) (hT : T ⊆ Rt) (hg1 : g⁻¹ ∈ Rt) (hg2 : Rt ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {g⁻¹})) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Rt ∪ (fun y => y * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩)) '' Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ ((Algebra.adjoin A ((C.secondChartAlgebra j m : Set L) ∪ {g⁻¹}) : Set L) ∪ T)) := by
  have hr0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.ratio_ne_zero H j
  have hn0 := H.generator_ne_zero j m
  have hX'RS : (C.secondChartAlgebra j m : Set L) ⊆
      Set.range (algebraMap A L) ∪ ((Algebra.adjoin A ((C.secondChartAlgebra j m : Set L) ∪ {g⁻¹}) : Set L) ∪ T) :=
    fun _ hx => Or.inr (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
  have hXjRS := fun x (hx : x ∈ (C.chartAlgebra j : Set L)) => hX'RS (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_refinedChart C j m hx)
  have hgRS : g⁻¹ ∈ Set.range (algebraMap A L) ∪ ((Algebra.adjoin A ((C.secondChartAlgebra j m : Set L) ∪ {g⁻¹}) : Set L) ∪ T) :=
    Or.inr (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
  have hRt : Rt ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪
      ((Algebra.adjoin A ((C.secondChartAlgebra j m : Set L) ∪ {g⁻¹}) : Set L) ∪ T)) := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono (Set.union_subset hXjRS (Set.singleton_subset_iff.2 hgRS)) (hg2 hx)
  have hZ : (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chartWithBase C Rt j : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪
      ((Algebra.adjoin A ((C.secondChartAlgebra j m : Set L) ∪ {g⁻¹}) : Set L) ∪ T)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoin_subset_integralClosureSet (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl ⟨a, rfl⟩)) (Set.union_subset hRt fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hXjRS x hx))
  have hGl : ∀ m', _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m'⟩ * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩) = C.centerGenerator j m' * (C.centerGenerator j m)⁻¹ := fun m' => by
    show (C.chartGenerator j * W0⁻¹) ^ (M + 1) * C.centerGenerator j m' * Ring.inverse ((C.chartGenerator j * W0⁻¹) ^ (M + 1) * C.centerGenerator j m) = _
    rw [Ring.inverse_eq_inv']
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_succ_mul_mul_inv_eq hr0 M
  have hrinv : (C.chartGenerator j * W0⁻¹)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Rt ∪ (fun y => y * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩)) '' Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M)) := by
    obtain ⟨b, hb, hs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_sum_eq_of_mem_gluedModule H M (hM j m M le_rfl)
    have e : (C.chartGenerator j * W0⁻¹)⁻¹ = ∑ p, b p * (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M p * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩)) := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hs]
      show _ = _ * Ring.inverse ((C.chartGenerator j * W0⁻¹) ^ (M + 1) * C.centerGenerator j m)
      rw [Ring.inverse_eq_inv', _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mul_inv_pow_succ_eq hr0 hn0 M]
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mem_integralClosureSet _ _ fun p _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (hb p))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr ⟨_, ⟨p, rfl⟩, rfl⟩))
  have hXjL : (C.chartAlgebra j : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Rt ∪ (fun y => y * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩)) '' Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M)) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_eq_integralClosureSet]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ (Set.union_subset ?_ ?_))
    · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))
    · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      show C.chartGenerator a * Ring.inverse (C.chartGenerator j) ∈ _
      have e : C.chartGenerator a * Ring.inverse (C.chartGenerator j) = (C.chartGenerator a * W0⁻¹) * (C.chartGenerator j * W0⁻¹)⁻¹ := by
        rw [Ring.inverse_eq_inv', _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.inv_ratio_eq H, mul_assoc, ← mul_assoc W0⁻¹, inv_mul_cancel₀ H.denominator_ne_zero, one_mul]
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.ratio_mem a))) hrinv
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_congr (Set.union_subset hRt ?_) (Set.union_subset ?_ (Set.union_subset ?_ ?_))
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    have hq := (hM q.1 q.2 (M + 1) (Nat.le_succ M)).2 j
    obtain ⟨z, hz, hs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum.1 hq
    change _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M q * _ ∈ _
    rw [show _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M q = (C.chartGenerator q.1 * W0⁻¹) ^ (M + 1) * C.centerGenerator q.1 q.2 from rfl, ← hs, Finset.sum_mul]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mem_integralClosureSet _ _ fun m' _ => ?_
    have e : z m' * C.centerGenerator j m' * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩) =
        z m' * (C.centerGenerator j m' * (C.centerGenerator j m)⁻¹) * (W0 * (C.chartGenerator j)⁻¹) ^ (M + 1) := by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.inv_ratio_eq H]
      show _ * Ring.inverse ((C.chartGenerator j * W0⁻¹) ^ (M + 1) * C.centerGenerator j m) = _
      rw [Ring.inverse_eq_inv']
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mul_inv_pow_succ_eq M
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (hZ (hz m')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hX'RS (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.generator_ratio_mem_refinedChart C j m m'))))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hXjRS _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.denominator_mul_inv_mem_chart H j))) _)
  · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoin_subset_integralClosureSet (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))) (Set.union_subset ?_ ?_)
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.refinedChart_eq_integralClosureSet]
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ (Set.union_subset hXjL ?_))
      · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (H.algebraMap_mem a))
      · rintro _ ⟨_, ⟨m', rfl⟩, rfl⟩
        show C.centerGenerator j m' * Ring.inverse (C.centerGenerator j m) ∈ _
        rw [show C.centerGenerator j m' * Ring.inverse (C.centerGenerator j m) = _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m'⟩ * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩) by
          rw [hGl m', Ring.inverse_eq_inv']]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr ⟨_, ⟨⟨j, m'⟩, rfl⟩, rfl⟩)
    · rw [Set.singleton_subset_iff]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hg1)
  · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (hT hx))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_generator (H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0) {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → L) (ht0 : ∀ D, t D ≠ 0)
    (htX : ∀ D, t D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹)))
    (htR : ∀ D, (t D)⁻¹ ∈ Rt) {φ : L} (hφ0 : φ ≠ 0)
    (hφY : φ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪
      (Set.range (fun D => (t D)⁻¹) ∪ Set.range t)))
    (hφR : φ⁻¹ ∈ Rt)
    (hRt : Rt ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪
      (Set.range (fun D => (t D)⁻¹) ∪ Set.range t) ∪ {φ⁻¹}))
    (Hom : L → Prop) (hone : Hom 1) (hmul : ∀ x y, Hom x → Hom y → Hom (x * y)) (hinv : ∀ x, Hom x → Hom x⁻¹)
    (hW : Hom W0) (hcc : ∀ j, Hom (C.chartGenerator j)) (htH : ∀ D, Hom (t D)) (hφH : Hom φ) (j : Fin C.chartCount) :
    ∃ g : L, Hom g ∧ g ∈ C.chartAlgebra j ∧ g⁻¹ ∈ Rt ∧ Rt ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {g⁻¹}) ∧
      ∀ D, t D ∈ Algebra.adjoin A ((C.chartAlgebra j : Set L) ∪ {g⁻¹}) := by
  have hpow : ∀ x n, Hom x → Hom (x ^ n) := fun x n hx => by
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  obtain ⟨w, hw⟩ : ∃ w, w = W0 * (C.chartGenerator j)⁻¹ := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := hw ▸ mul_ne_zero H.denominator_ne_zero (inv_ne_zero (H.centre_ne_zero j))
  have hwX : w ∈ C.chartAlgebra j := hw ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.denominator_mul_inv_mem_chart H j
  have hwinv : w⁻¹ = C.chartGenerator j * W0⁻¹ := by rw [hw, mul_inv, inv_inv, mul_comm]
  have hwH : Hom w := hw ▸ hmul _ _ hW (hinv _ (hcc j))
  have hXic := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_chart_subset C j
  have hG1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹)) ⊆
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {w⁻¹}) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, rfl⟩; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl ((C.chartAlgebra j).algebraMap_mem a))
    · rintro _ ⟨a, rfl⟩
      show C.chartGenerator a * W0⁻¹ ∈ _
      have e : C.chartGenerator a * W0⁻¹ = C.chartGenerator a * (C.chartGenerator j)⁻¹ * w⁻¹ := by
        rw [hwinv, mul_assoc, ← mul_assoc (C.chartGenerator j)⁻¹, inv_mul_cancel₀ (H.centre_ne_zero j), one_mul]
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.centre_ratio_mem_chart C j a))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl))
  obtain ⟨tt, htt⟩ : ∃ tt, tt = ∏ D, t D := ⟨_, rfl⟩
  have htt0 : tt ≠ 0 := htt ▸ Finset.prod_ne_zero_iff.2 fun D _ => ht0 D
  have httH : Hom tt := htt ▸ Finset.prod_induction _ Hom hmul hone fun D _ => htH D
  obtain ⟨N1, hN1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv hXic hwX (hG1 (htt ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_integralClosureSet _ _ fun D _ => htX D))
  obtain ⟨u, hu⟩ : ∃ u, u = w * (w ^ N1 * tt) := ⟨_, rfl⟩
  have hv0 : w ^ N1 * tt ≠ 0 := mul_ne_zero (pow_ne_zero _ hw0) htt0
  have hu0 : u ≠ 0 := hu ▸ mul_ne_zero hw0 hv0
  have huX : u ∈ C.chartAlgebra j := hu ▸ (C.chartAlgebra j).mul_mem hwX hN1
  have huH : Hom u := hu ▸ hmul _ _ hwH (hmul _ _ (hpow _ _ hwH) httH)
  have hwu : w⁻¹ = u⁻¹ * (w ^ N1 * tt) := by
    rw [hu, mul_inv, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
  have hG2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {w⁻¹}) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {u⁻¹}) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)) ?_)
    rw [Set.singleton_subset_iff, hwu]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hN1))
  have htinv : ∀ D, (t D)⁻¹ = u⁻¹ * w ^ (N1 + 1) * ∏ D' ∈ Finset.univ.erase D, t D' := fun D => by
    have hP : tt = t D * ∏ D' ∈ Finset.univ.erase D, t D' :=
      htt.trans (Finset.mul_prod_erase Finset.univ t (Finset.mem_univ D)).symm
    have hu2 : u = w ^ (N1 + 1) * (∏ D' ∈ Finset.univ.erase D, t D') * t D := by rw [hu, hP]; ring
    refine (inv_eq_of_mul_eq_one_right ?_)
    calc t D * (u⁻¹ * w ^ (N1 + 1) * ∏ D' ∈ Finset.univ.erase D, t D') = u⁻¹ * u := by rw [hu2]; ring
      _ = 1 := inv_mul_cancel₀ hu0
  have hSg : Set.range (algebraMap A L) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪
      (Set.range (fun D => (t D)⁻¹) ∪ Set.range t) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {u⁻¹}) := by
    refine Set.union_subset (fun x hx => hG2 (hG1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ hx))) (Set.union_subset ?_ ?_)
    · rintro _ ⟨D, rfl⟩
      show (t D)⁻¹ ∈ _
      rw [htinv D]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl ((C.chartAlgebra j).pow_mem hwX _))))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_integralClosureSet _ _ fun D' _ => hG2 (hG1 (htX D')))
    · rintro _ ⟨D, rfl⟩; exact hG2 (hG1 (htX D))
  obtain ⟨N2, hN2⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv hXic huX (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset hSg hφY)
  have hy0 : u ^ N2 * φ ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) hφ0
  have hug : u⁻¹ = (u * (u ^ N2 * φ))⁻¹ * (u ^ N2 * φ) := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  have hφg : φ⁻¹ = (u * (u ^ N2 * φ))⁻¹ * u ^ (N2 + 1) := by
    refine (inv_eq_of_mul_eq_one_right ?_)
    calc φ * ((u * (u ^ N2 * φ))⁻¹ * u ^ (N2 + 1)) = (u * (u ^ N2 * φ))⁻¹ * (u * (u ^ N2 * φ)) := by ring
      _ = 1 := inv_mul_cancel₀ (mul_ne_zero hu0 hy0)
  have hG3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {u⁻¹}) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((C.chartAlgebra j : Set L) ∪ {(u * (u ^ N2 * φ))⁻¹}) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)) ?_)
    rw [Set.singleton_subset_iff, hug]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hN2))
  refine ⟨u * (u ^ N2 * φ), hmul _ _ huH (hmul _ _ (hpow _ _ huH) hφH), (C.chartAlgebra j).mul_mem huX hN2, ?_, ?_, ?_⟩
  · have hu' : u⁻¹ = (C.chartGenerator j * W0⁻¹) ^ (N1 + 1) * ∏ D, (t D)⁻¹ := by
      rw [Finset.prod_inv_distrib, ← htt, ← hwinv, hu, mul_inv, mul_inv, ← inv_pow]
      ring
    have e : (u * (u ^ N2 * φ))⁻¹ = (u⁻¹) ^ (N2 + 1) * φ⁻¹ := by
      rw [mul_inv, mul_inv, ← inv_pow]
      ring
    rw [e, hu']
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset H.integrallyClosed (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset H.integrallyClosed (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset H.integrallyClosed (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset H.integrallyClosed (H.ratio_mem j) _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_of_integralClosureSet_subset H.integrallyClosed _ _ fun D _ => htR D)) _) hφR
  · refine fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset (fun y hy => hG3 (hSg hy)) ?_) (hRt hx)
    rw [Set.singleton_subset_iff, hφg]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl ((C.chartAlgebra j).pow_mem huX _)))
  · intro D
    obtain ⟨N3, hN3⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv hXic hwX (hG1 (htX D))
    have e : t D = ((u * (u ^ N2 * φ))⁻¹ * (u ^ N2 * φ) * (w ^ N1 * tt)) ^ N3 * (w ^ N3 * t D) := by
      rw [← hug, ← hwu, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, one_mul]
    rw [e]
    obtain ⟨S, hS⟩ : ∃ S : Subalgebra A L, S = Algebra.adjoin A ((C.chartAlgebra j : Set L) ∪ {(u * (u ^ N2 * φ))⁻¹}) :=
      ⟨_, rfl⟩
    rw [← hS]
    have hXa : ∀ z ∈ C.chartAlgebra j, z ∈ S := fun z hz => hS ▸ Algebra.subset_adjoin (Or.inl hz)
    have hgS : (u * (u ^ N2 * φ))⁻¹ ∈ S := hS ▸ Algebra.subset_adjoin (Or.inr rfl)
    exact S.mul_mem (S.pow_mem (S.mul_mem (S.mul_mem hgS (hXa _ hN2)) (hXa _ hN1)) _) (hXa _ hN3)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingChainCharts
