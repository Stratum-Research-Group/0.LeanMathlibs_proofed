import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {c x : K} (hc : c ∈ R) (hx : x ∈ spanIn R S) :
    c * x ∈ spanIn R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨c, hc⟩ : R) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem setOf_exists_mul_eq_mul (I J : Set K) : {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} = I * J := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem spanIn_products_eq_spanIn_mul (R : Subalgebra k K) (S1 S2 : Set K) :
    spanIn R {f | ∃ a ∈ spanIn R S1, ∃ b ∈ spanIn R S2, f = a * b} = spanIn R (S1 * S2) := by
  rw [setOf_exists_mul_eq_mul]
  unfold spanIn
  rw [← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span hx

theorem spanIn_mul_spanIn_singleton_eq_image {R : Subalgebra k K} {g : K} {I T : Set K} (hI : I = spanIn R T) :
    spanIn R {f | ∃ a ∈ spanIn R {g}, ∃ b ∈ I, f = a * b} = (g * ·) '' I := by
  subst hI
  apply Set.Subset.antisymm
  · intro x hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 ha
      exact ⟨c * b, mul_mem_spanIn hc hb, by ring⟩
    | zero => exact ⟨0, (Submodule.span R T).zero_mem, mul_zero g⟩
    | add y z _ _ hy hz =>
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := hz
      exact ⟨b + c, (Submodule.span R T).add_mem hb hc, by ring⟩
    | smul t y _ hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      refine ⟨(t : K) * b, mul_mem_spanIn t.2 hb, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul]
      ring
  · rintro _ ⟨b, hb, rfl⟩
    exact mem_spanIn_of_mem ⟨g, mem_spanIn_of_mem rfl, b, hb, rfl⟩

theorem span_singleton_pow (R : Subalgebra k K) (g : K) :
    ∀ i : ℕ, (Submodule.span R {g} : Submodule R K) ^ i = Submodule.span R {g ^ i}
  | 0 => by
    rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | i + 1 => by
    rw [pow_succ, span_singleton_pow R g i, Submodule.span_mul_span, Set.singleton_mul_singleton,
      pow_succ]

theorem exists_mem_span_pow_of_mem_span_image_mul_pow (R : Subalgebra k K) (g : K) (I : Set K) (i : ℕ) {c : K}
    (hc : c ∈ (Submodule.span R ((g * ·) '' I) : Submodule R K) ^ i) :
    ∃ z ∈ (Submodule.span R I : Submodule R K) ^ i, g ^ i * z = c := by
  rw [← Set.singleton_mul, ← Submodule.span_mul_span, mul_pow, span_singleton_pow] at hc
  exact Submodule.mem_span_singleton_mul.1 hc

theorem idealIntegralClosure_image_mul_eq {R : Subalgebra k K} {g : K} (hg : g ≠ 0) {I : Set K}
    (hicl : idealIntegralClosure R I = I) : idealIntegralClosure R ((g * ·) '' I) = (g * ·) '' I := by
  apply Set.Subset.antisymm
  · rintro f ⟨n, c, hn, hc, heq⟩
    have hc' : ∀ i, ∃ z ∈ (Submodule.span R I : Submodule R K) ^ i, g ^ i * z = c i :=
      fun i => exists_mem_span_pow_of_mem_span_image_mul_pow R g I i (hc i)
    choose z hz hzc using hc'
    refine ⟨f / g, ?_, by field_simp⟩
    rw [← hicl]
    refine ⟨n, z, hn, hz, ?_⟩
    have key : (f / g) ^ n + ∑ i ∈ Finset.range n, z (n - i) * (f / g) ^ i =
        (f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i) / g ^ n := by
      rw [add_div, Finset.sum_div, div_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      rw [← hzc (n - i), div_pow]
      have e : g ^ n = g ^ (n - i) * g ^ i := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
      rw [e]
      field_simp
    rw [key, heq, zero_div]
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨1, fun i => if i = 1 then -(g * b) else 0, one_pos, ?_, ?_⟩
    · intro i
      show (if i = 1 then -(g * b) else 0) ∈ _
      split_ifs with h
      · subst h
        rw [pow_one]
        exact (Submodule.span R _).neg_mem (Submodule.subset_span ⟨b, hb, rfl⟩)
      · exact Submodule.zero_mem _
    · simp

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial
