import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.Basic
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine

section
variable {E K : Type u} [Field E] [Field K] [Algebra E K] {vE : Valuation E ℝ≥0} {v : Valuation K ℝ≥0}

theorem sub_ne_zero_of_transcendental {t : K} (ht : Transcendental E t) (α : E) : t - algebraMap E K α ≠ 0 := by
  intro h0
  exact ht (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap α)

theorem transcendental_mul_add {t : K} (ht : Transcendental E t) (α : E) {c : E} (hc : c ≠ 0) :
    Transcendental E ((t - algebraMap E K α) / algebraMap E K c) := by
  intro hz
  have hc' : algebraMap E K c ≠ 0 := (map_ne_zero (algebraMap E K)).2 hc
  have e : t = algebraMap E K c * ((t - algebraMap E K α) / algebraMap E K c) + algebraMap E K α := by
    field_simp; ring
  exact ht (e ▸ ((isAlgebraic_algebraMap c).mul hz).add (isAlgebraic_algebraMap α))

theorem map_X_sub_C (h : ∀ a : E, v (algebraMap E K a) = vE a) {t : K} {α₀ c : E} (hc0 : c ≠ 0)
    (hcv : vE c = v (t - algebraMap E K α₀)) (α : E) (hα : v (t - algebraMap E K α₀) ≤ v (t - algebraMap E K α)) :
    baseRing v (Algebra.adjoin vE.integer {(t - algebraMap E K α₀) / algebraMap E K c}) (t - algebraMap E K α) := by
  set z : K := (t - algebraMap E K α₀) / algebraMap E K c with hz
  set B := Algebra.adjoin vE.integer {z} with hB
  have hzB : z ∈ B := Algebra.subset_adjoin rfl
  have hc' : algebraMap E K c ≠ 0 := (map_ne_zero (algebraMap E K)).2 hc0
  have hvc : vE c ≠ 0 := (Valuation.ne_zero_iff vE).2 hc0
  have hz1 : v z = 1 := by rw [hz, map_div₀, h, ← hcv, div_self hvc]
  have e0 : t - algebraMap E K α = algebraMap E K c * z + algebraMap E K (α₀ - α) := by
    rw [hz, map_sub]; field_simp; ring
  rcases le_or_gt (vE (α₀ - α)) (vE c) with hβ | hβ
  · refine ⟨c, z + algebraMap E K ((α₀ - α) / c), 1, hc0, B.add_mem hzB (C_mem B ?_), B.one_mem, ?_, map_one v, ?_⟩
    · rw [map_div₀]; exact div_le_one_of_le₀ hβ zero_le
    · have e1 : t - algebraMap E K α = algebraMap E K c * (z + algebraMap E K ((α₀ - α) / c)) := by
        rw [e0, map_div₀]; field_simp
      have h1 : v (t - algebraMap E K α) = vE c := by
        refine le_antisymm ?_ (hcv ▸ hα)
        rw [e0]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul, h, hz1, mul_one]
        · rw [h]; exact hβ
      have h2 := congrArg v e1
      rw [h1, map_mul, h] at h2
      exact (mul_right_injective₀ hvc (by simpa using h2)).symm
    · rw [mul_one, e0, map_div₀]; field_simp
  · have hβ0 : α₀ - α ≠ 0 := by
      intro h0; rw [h0, map_zero] at hβ; exact absurd hβ (not_lt.2 zero_le)
    have hβ' : algebraMap E K (α₀ - α) ≠ 0 := (map_ne_zero (algebraMap E K)).2 hβ0
    refine ⟨α₀ - α, 1 + algebraMap E K (c / (α₀ - α)) * z, 1, hβ0,
      B.add_mem B.one_mem (B.mul_mem (C_mem B ?_) hzB), B.one_mem, ?_, map_one v, ?_⟩
    · rw [map_div₀]; exact div_le_one_of_le₀ hβ.le zero_le
    · apply Valuation.map_one_add_of_lt
      rw [map_mul, h, hz1, mul_one, map_div₀]
      exact (div_lt_one (lt_of_le_of_lt zero_le hβ)).2 hβ
    · rw [mul_one, e0, map_div₀]; field_simp; ring

end

theorem line_of_residueField_transcendental : firstCaseLine.{u} := by
  intro E K _ _ _ _ vE v h t ht hg hc
  letI := FormalSmoothness.integralAlgebra vE v h
  intro S
  classical
  choose P Q hQ hPQ using hg
  let Λ : Finset E := insert 0 (S.biUnion fun x => (P (x : K)).roots.toFinset ∪ (Q (x : K)).roots.toFinset)
  obtain ⟨α₀, -, hmin⟩ := Finset.exists_min_image Λ (fun α => v (t - algebraMap E K α)) ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨c, hcv⟩ := hc α₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hcv
    exact sub_ne_zero_of_transcendental ht α₀ ((Valuation.zero_iff v).1 hcv.symm)
  have hvc : vE c ≠ 0 := (Valuation.ne_zero_iff vE).2 hc0
  have hz1 : v ((t - algebraMap E K α₀) / algebraMap E K c) = 1 := by rw [map_div₀, h, ← hcv, div_self hvc]
  let z : v.integer := ⟨(t - algebraMap E K α₀) / algebraMap E K c, hz1.le⟩
  refine ⟨z, transcendental_of_isIntegral vE v h z (transcendental_mul_add ht α₀ hc0), fun x hx => ?_⟩
  apply valuation_eq_of_residue_eq vE v h {z} x
  rw [Set.image_singleton]
  by_cases hx0 : (x : K) = 0
  · exact ⟨1, Subalgebra.one_mem _, map_one v, by rw [hx0, zero_mul]; exact Subalgebra.zero_mem _⟩
  have hlin : ∀ α ∈ Λ, baseRing v (Algebra.adjoin vE.integer {(t - algebraMap E K α₀) / algebraMap E K c}) (t - algebraMap E K α) :=
    fun α hα => map_X_sub_C h hc0 hcv α (hmin α hα)
  have hP0 : P (x : K) ≠ 0 := by
    intro h0
    apply hx0
    rw [hPQ (x : K), h0, map_zero, zero_div]
  have hQ0 : Q (x : K) ≠ 0 := by
    intro h0
    exact hQ (x : K) (by rw [h0, map_zero])
  have hrp : baseRing v (Algebra.adjoin vE.integer {(t - algebraMap E K α₀) / algebraMap E K c}) (x : K) := by
    rw [hPQ (x : K)]
    refine (map_aeval t _ hP0 fun α hα => hlin α ?_).map_div (map_aeval t _ hQ0 fun α hα => hlin α ?_)
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_left _ (Multiset.mem_toFinset.2 hα)⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_right _ (Multiset.mem_toFinset.2 hα)⟩)
  exact hrp.map_algebraMap h x.2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine
