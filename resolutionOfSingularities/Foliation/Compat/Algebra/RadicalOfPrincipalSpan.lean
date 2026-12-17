import Foliation.Compat.Algebra.TaylorCoordinateChange
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
private lemma mem_radical_iff' {R : Subalgebra k K} {I : Set K} {x : K} :
    x ∈ radical R I ↔
      x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ spanIn R I := Iff.rfl

private lemma mem_spanIn_singleton_iff' {R : Subalgebra k K} {m x : K} :
    x ∈ spanIn R {m} ↔ ∃ c : R, (c : K) * m = x := by
  change x ∈ Submodule.span R {m} ↔ _
  rw [Submodule.mem_span_singleton]
  simp only [Subalgebra.smul_def, smul_eq_mul]

private lemma laurentMonomial_add' {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  change ((∏ i, e i ^ (a + b) i : Kˣ) : K) = ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, e i ^ b i : Kˣ) : K)
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

private lemma laurentMonomial_zero' {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e (0 : Fin r → ℤ) = 1 := by
  change ((∏ i, e i ^ (0 : Fin r → ℤ) i : Kˣ) : K) = 1
  simp

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : spanIn R T ⊆ spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  change x ∈ Submodule.span R' T
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R') • y := by
      simp only [Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hy
theorem pow_mem_spanIn_singleton_iff {R : Subalgebra k K} {m : K} (hm : m ∈ R) {x : K} (hx : x ∈ R) (n : ℕ) :
    x ^ n ∈ spanIn R {m} ↔ (⟨x, hx⟩ : R) ^ n ∈ Ideal.span {(⟨m, hm⟩ : R)} := by
  rw [Ideal.mem_span_singleton']
  refine (mem_spanIn_singleton_iff' (R := R) (m := m) (x := x ^ n)).trans ?_
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (by simp [hc])⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this
theorem mem_radical_singleton_iff {R : Subalgebra k K} {m : K} (hm : m ∈ R) {x : K} (hx : x ∈ R) :
    x ∈ radical R {m} ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · intro h
    obtain ⟨-, n, hn⟩ := mem_radical_iff'.1 h
    exact ⟨n, (pow_mem_spanIn_singleton_iff hm hx n).1 hn⟩
  · rintro ⟨n, hn⟩
    exact mem_radical_iff'.2 ⟨hx, n, (pow_mem_spanIn_singleton_iff hm hx n).2 hn⟩
theorem spanIn_subset_radical_singleton {R : Subalgebra k K} {m : K} (hm : m ∈ R) {T : Set K} (hT : T ⊆ radical R {m}) :
    spanIn R T ⊆ radical R {m} := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero =>
    refine mem_radical_iff'.2 ⟨zero_mem R, 1, ?_⟩
    rw [pow_one]
    exact (Submodule.zero_mem (Submodule.span R {m}) : _)
  | add y z _ _ hy hz =>
    have hyR : y ∈ R := (mem_radical_iff'.1 hy).1
    have hzR : z ∈ R := (mem_radical_iff'.1 hz).1
    have hy' := (mem_radical_singleton_iff hm hyR).1 hy
    have hz' := (mem_radical_singleton_iff hm hzR).1 hz
    exact (mem_radical_singleton_iff hm (add_mem hyR hzR)).2 (add_mem hy' hz')
  | smul a y _ hy =>
    have hyR : y ∈ R := (mem_radical_iff'.1 hy).1
    have hy' := (mem_radical_singleton_iff hm hyR).1 hy
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact (mem_radical_singleton_iff hm (mul_mem a.2 hyR)).2 (Ideal.mul_mem_left _ a hy')
theorem mem_radical_of_pow_mem {R : Subalgebra k K} {m : K} {x : K} (hx : x ∈ R) (n : ℕ) (h : x ^ n ∈ radical R {m}) :
    x ∈ radical R {m} := by
  obtain ⟨-, j, hj⟩ := mem_radical_iff'.1 h
  refine mem_radical_iff'.2 ⟨hx, n * j, ?_⟩
  rw [pow_mul]
  exact hj
theorem radical_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') {m : K} : radical R {m} ⊆ radical R' {m} := by
  intro x hx
  obtain ⟨hxR, n, hn⟩ := mem_radical_iff'.1 hx
  exact mem_radical_iff'.2 ⟨h hxR, n, spanIn_subset_of_le h hn⟩
theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (N : ℕ) : LogCharts.laurentMonomial e (N • a) = LogCharts.laurentMonomial e a ^ N := by
  change ((∏ i, e i ^ (N • a) i : Kˣ) : K) = ((∏ i, e i ^ a i : Kˣ) : K) ^ N
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
theorem laurentMonomial_mem_of_mem_cone {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    LogCharts.laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0
    rw [laurentMonomial_zero']
    exact one_mem R
  · have hmem : LogCharts.laurentMonomial C.e a ∈ nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact hmem.1
theorem subset_radical_laurentMonomial {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hπ : π R ⊆ R)
    {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : π R ⊆ radical R {LogCharts.laurentMonomial C.e a} := by
  intro f hf
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := C.bdry
  have hfR : f ∈ R := hπ hf
  have hf1 : f ∈ radical R (π R) := by
    refine mem_radical_iff'.2 ⟨hfR, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span hf
  rw [hrad] at hf1
  obtain ⟨-, j, hj⟩ := mem_radical_iff'.1 hf1
  obtain ⟨c, hc⟩ := mem_spanIn_singleton_iff'.1 hj
  obtain ⟨n, hn⟩ := hgen a ha
  have hb : LogCharts.laurentMonomial C.e (n • a₀ - a) ∈ R := laurentMonomial_mem_of_mem_cone C hn
  have key : LogCharts.laurentMonomial C.e (n • a₀ - a) * LogCharts.laurentMonomial C.e a = LogCharts.laurentMonomial C.e a₀ ^ n := by
    rw [← laurentMonomial_add', sub_add_cancel, LogOrder.laurentMonomial_nsmul]
  refine mem_radical_iff'.2 ⟨hfR, j * n, ?_⟩
  refine mem_spanIn_singleton_iff'.2 ⟨⟨(c : K) ^ n * LogCharts.laurentMonomial C.e (n • a₀ - a), mul_mem (pow_mem c.2 n) hb⟩, ?_⟩
  show (c : K) ^ n * LogCharts.laurentMonomial C.e (n • a₀ - a) * LogCharts.laurentMonomial C.e a = f ^ (j * n)
  rw [_root_.mul_assoc, key, pow_mul, ← hc, mul_pow]
  rfl
end Foliation.Compat.Algebra.LogOrder
