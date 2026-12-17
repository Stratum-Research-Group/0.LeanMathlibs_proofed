import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
open MvPowerSeries
namespace Desingularization.LogResolution.Torification.SpanInIdeals
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem smul_eq_coe_mul (R : Subalgebra k K) (a : R) (x : K) : a • x = (a : K) * x := rfl

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem zero_mem_spanIn (R : Subalgebra k K) (S : Set K) : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.zero_mem _

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) :
    x + y ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.add_mem _ hx hy

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    a * x ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem spanIn_subset_of_add_mem_of_mul_mem {R : Subalgebra k K} {S T : Set K} (hS : S ⊆ T) (h0 : (0 : K) ∈ T)
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hmul : ∀ a ∈ R, ∀ x ∈ T, a * x ∈ T) : Desingularization.LogRegularModels.spanIn R S ⊆ T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul a x _ hx => exact hmul a a.2 x hx

theorem spanIn_subset_subalgebra {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R :=
  spanIn_subset_of_add_mem_of_mul_mem hS (zero_mem R) (fun _ hx _ hy => add_mem hx hy) (fun _ ha _ hx => mul_mem ha hx)

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} {S : Set K} (h : R ≤ R') : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S :=
  spanIn_subset_of_add_mem_of_mul_mem (subset_spanIn _ _) (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ ha _ hx => mul_mem_spanIn (h ha) hx)

theorem spanIn_idem (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S :=
  Set.Subset.antisymm (spanIn_subset_of_add_mem_of_mul_mem subset_rfl (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ ha _ hx => mul_mem_spanIn ha hx)) (subset_spanIn _ _)

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S :=
  Set.Subset.antisymm (by
      calc Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) ⊆ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R' S) := spanIn_mono (spanIn_subset_spanIn_of_le h)
        _ = _ := spanIn_idem _ _) (spanIn_mono (subset_spanIn _ _))

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ a ∈ R, x = a * m := by
  change x ∈ Submodule.span R {m} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_inter_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    Desingularization.LogRegularModels.spanIn R {f | f ∈ R ∧ f ∈ Desingularization.LogRegularModels.spanIn R' S} = {f | f ∈ R ∧ f ∈ Desingularization.LogRegularModels.spanIn R' S} :=
  Set.Subset.antisymm (spanIn_subset_of_add_mem_of_mul_mem subset_rfl ⟨zero_mem R, zero_mem_spanIn _ _⟩
    (fun _ hx _ hy => ⟨add_mem hx.1 hy.1, add_mem_spanIn hx.2 hy.2⟩)
    (fun _ ha _ hx => ⟨mul_mem ha hx.1, mul_mem_spanIn (h ha) hx.2⟩)) (subset_spanIn _ _)

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem pow_mem_spanIn_of_le {R : Subalgebra k K} {S : Set K} {x : K} {n i : ℕ} (hx : x ∈ R) (hn : n ≤ i)
    (h : x ^ n ∈ Desingularization.LogRegularModels.spanIn R S) : x ^ i ∈ Desingularization.LogRegularModels.spanIn R S := by
  have e : x ^ i = x ^ (i - n) * x ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  rw [e]
  exact mul_mem_spanIn (pow_mem hx _) h

theorem spanIn_radical {R : Subalgebra k K} {I : Set K} : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical R I) = Desingularization.LogRegularModels.radical R I := by
  refine Set.Subset.antisymm (spanIn_subset_of_add_mem_of_mul_mem subset_rfl ⟨zero_mem R, 1, by simpa using zero_mem_spanIn R I⟩ ?_ ?_)
    (subset_spanIn _ _)
  · rintro x ⟨hx, n, hn⟩ y ⟨hy, m, hm⟩
    refine ⟨add_mem hx hy, n + m, ?_⟩
    rw [add_pow]
    refine Submodule.sum_mem _ fun i hi => ?_
    rcases le_or_gt n i with h | h
    · have := mul_mem_spanIn (S := I) (mul_mem (pow_mem hy (n + m - i)) (natCast_mem R ((n + m).choose i)))
        (pow_mem_spanIn_of_le hx h hn)
      have e : x ^ i * y ^ (n + m - i) * ((n + m).choose i : K)
          = y ^ (n + m - i) * ((n + m).choose i : K) * x ^ i := by ring
      rw [e]
      exact this
    · have h2 : m ≤ n + m - i := by omega
      have := mul_mem_spanIn (S := I) (mul_mem (pow_mem hx i) (natCast_mem R ((n + m).choose i)))
        (pow_mem_spanIn_of_le hy h2 hm)
      have e : x ^ i * y ^ (n + m - i) * ((n + m).choose i : K)
          = x ^ i * ((n + m).choose i : K) * y ^ (n + m - i) := by ring
      rw [e]
      exact this
  · rintro a ha x ⟨hx, n, hn⟩
    refine ⟨mul_mem ha hx, n, ?_⟩
    rw [mul_pow]
    exact mul_mem_spanIn (pow_mem ha n) hn

theorem radical_mono {R R' : Subalgebra k K} {I I' : Set K} (h : R ≤ R') (hI : I ⊆ Desingularization.LogRegularModels.spanIn R' I') :
    Desingularization.LogRegularModels.radical R I ⊆ Desingularization.LogRegularModels.radical R' I' := by
  rintro x ⟨hx, n, hn⟩
  refine ⟨h hx, n, ?_⟩
  have h1 := spanIn_subset_spanIn_of_le (S := I) h hn
  have h2 : Desingularization.LogRegularModels.spanIn R' I ⊆ Desingularization.LogRegularModels.spanIn R' I' := by
    calc Desingularization.LogRegularModels.spanIn R' I ⊆ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R' I') := spanIn_mono hI
      _ = _ := spanIn_idem _ _
  exact h2 h1

theorem subset_radical {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) : I ⊆ Desingularization.LogRegularModels.radical R I :=
  fun x hx => ⟨hI hx, 1, by simpa using subset_spanIn R I hx⟩

end Desingularization.LogResolution.Torification.SpanInIdeals
