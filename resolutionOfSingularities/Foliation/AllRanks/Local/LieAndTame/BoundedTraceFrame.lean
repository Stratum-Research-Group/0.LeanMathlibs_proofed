import Mathlib
import Foliation.Curves.Local.Derivations.UltrametricNormLemmas

open Polynomial

universe u

namespace Foliation.AllRanks.Local.LieAndTame

variable {Ω : Type u} [NormedField Ω]

def HasBoundedTraceFrame (F L : Type*) [Field F] [Field L] [Algebra F L] (j : L →+* Ω) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → L),
    (∀ y : L, y = ∑ i, a i * algebraMap F L (Algebra.trace F L (b i * y))) ∧
    ∀ i, ‖j (a i)‖ * ‖j (b i)‖ ≤ 1

theorem hasBoundedTraceFrame_of_finrank_eq_one (F L : Type*) [Field F] [Field L] [Algebra F L] (j : L →+* Ω)
    (h : Module.finrank F L = 1) : HasBoundedTraceFrame F L j := by
  refine ⟨1, fun _ => 1, fun _ => 1, ?_, ?_⟩
  · intro y
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).mp h y
    simp [Algebra.smul_def, Algebra.trace_algebraMap, h]
  · intro i; simp

theorem hasBoundedTraceFrame_of_algEquiv {F L L' : Type*} [Field F] [Field L] [Field L'] [Algebra F L] [Algebra F L']
    {j : L →+* Ω} {j' : L' →+* Ω} (e : L ≃ₐ[F] L') (hj : ∀ x, j' (e x) = j x) (h : HasBoundedTraceFrame F L j) :
    HasBoundedTraceFrame F L' j' := by
  obtain ⟨n, a, b, hy, hn⟩ := h
  refine ⟨n, fun i => e (a i), fun i => e (b i), ?_, ?_⟩
  · intro y
    conv_lhs => rw [← e.apply_symm_apply y, hy (e.symm y)]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_mul, AlgEquiv.commutes, ← Algebra.trace_eq_of_algEquiv e, _root_.map_mul, e.apply_symm_apply]
  · intro i; simp only [hj]; exact hn i

theorem hasBoundedTraceFrame_trans {F A B : Type*} [Field F] [Field A] [Field B] [Algebra F A] [Algebra A B]
    [Algebra F B] [IsScalarTower F A B] [FiniteDimensional F A] [FiniteDimensional A B]
    {jA : A →+* Ω} {jB : B →+* Ω} (hj : ∀ x, jB (algebraMap A B x) = jA x)
    (hA : HasBoundedTraceFrame F A jA) (hB : HasBoundedTraceFrame A B jB) : HasBoundedTraceFrame F B jB := by
  obtain ⟨n, a, b, hya, hna⟩ := hA
  obtain ⟨m, c, d, hyc, hnc⟩ := hB
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun k => algebraMap A B (a (e.symm k).1) * c (e.symm k).2,
    fun k => algebraMap A B (b (e.symm k).1) * d (e.symm k).2, ?_, ?_⟩
  · intro y
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have key : ∀ i l, Algebra.trace F B (algebraMap A B (b i) * d l * y) =
        Algebra.trace F A (b i * Algebra.trace A B (d l * y)) := by
      intro i l
      rw [← Algebra.trace_trace (S := A), mul_assoc, ← Algebra.smul_def,
        LinearMap.map_smul, smul_eq_mul]
    simp only [key]
    conv_lhs => rw [hyc y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [hya (Algebra.trace A B (d l * y))]
    rw [_root_.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_mul, IsScalarTower.algebraMap_apply F A B]
    ring
  · intro k
    rw [_root_.map_mul, _root_.map_mul, norm_mul, norm_mul, hj, hj]
    have h1 := hna (e.symm k).1
    have h2 := hnc (e.symm k).2
    calc ‖jA (a (e.symm k).1)‖ * ‖jB (c (e.symm k).2)‖ * (‖jA (b (e.symm k).1)‖ * ‖jB (d (e.symm k).2)‖)
        = (‖jA (a (e.symm k).1)‖ * ‖jA (b (e.symm k).1)‖) * (‖jB (c (e.symm k).2)‖ * ‖jB (d (e.symm k).2)‖) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1

theorem hasBoundedTraceFrame_of_separable_of_tower [IsUltrametricDist Ω] [IsAlgClosed Ω] {F A B : Type*} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra A B] [Algebra F B] [IsScalarTower F A B] [FiniteDimensional F A]
    [FiniteDimensional A B] [Algebra.IsSeparable A B] [Algebra A Ω] {jB : B →+* Ω}
    (hiso : ∀ (σ : B →ₐ[A] Ω) (x : B), ‖σ x‖ = ‖jB x‖)
    (hd : ‖((Module.finrank A B : ℕ) : Ω)‖ = 1)
    (h : HasBoundedTraceFrame F B jB) : HasBoundedTraceFrame F A (algebraMap A Ω) := by
  obtain ⟨n, a, b, hy, hn⟩ := h
  have hd0 : ((Module.finrank A B : ℕ) : A) ≠ 0 := by
    intro h0
    have : ((Module.finrank A B : ℕ) : Ω) = 0 := by rw [← _root_.map_natCast (algebraMap A Ω), h0, _root_.map_zero]
    rw [this, norm_zero] at hd; exact zero_ne_one hd
  have hbound : ∀ x : B, ‖algebraMap A Ω (Algebra.trace A B x)‖ ≤ ‖jB x‖ := by
    intro x
    rw [trace_eq_sum_embeddings Ω]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun σ _ => (hiso σ x).le
  refine ⟨n, fun i => Algebra.trace A B (a i) / (Module.finrank A B : A),
    fun i => Algebra.trace A B (b i), ?_, ?_⟩
  · intro y
    have e1 := congrArg (Algebra.trace A B) (hy (algebraMap A B y))
    rw [Algebra.trace_algebraMap, _root_.map_sum, nsmul_eq_mul] at e1
    have e2 : ∀ i, Algebra.trace A B (a i * algebraMap F B
        (Algebra.trace F B (b i * algebraMap A B y))) =
        Algebra.trace A B (a i) * algebraMap F A (Algebra.trace F A (Algebra.trace A B (b i) * y)) := by
      intro i
      have t1 : Algebra.trace F B (b i * algebraMap A B y) =
          Algebra.trace F A (Algebra.trace A B (b i) * y) := by
        rw [← Algebra.trace_trace (S := A), mul_comm (b i), ← Algebra.smul_def,
          LinearMap.map_smul, smul_eq_mul, mul_comm]
      rw [t1, IsScalarTower.algebraMap_apply F A B, mul_comm (a i), ← Algebra.smul_def,
        LinearMap.map_smul, smul_eq_mul, mul_comm]
    simp only [e2] at e1
    have e3 : y = (∑ i, Algebra.trace A B (a i) *
        algebraMap F A (Algebra.trace F A (Algebra.trace A B (b i) * y))) / (Module.finrank A B : A) := by
      rw [← e1]; field_simp
    conv_lhs => rw [e3]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro i
    rw [map_div₀, norm_div, _root_.map_natCast, hd, div_one]
    calc ‖algebraMap A Ω (Algebra.trace A B (a i))‖ * ‖algebraMap A Ω (Algebra.trace A B (b i))‖
        ≤ ‖jB (a i)‖ * ‖jB (b i)‖ := mul_le_mul (hbound _) (hbound _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ 1 := hn i

end Foliation.AllRanks.Local.LieAndTame
