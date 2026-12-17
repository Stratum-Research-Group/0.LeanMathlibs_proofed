import Desingularization.SemistableReduction.SncBlowups.PureTranscendentalExtension
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsGaussExtensionLift
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def fractionIntermediateField (S : Subalgebra k K') : IntermediateField k K' where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    rw [div_add_div _ _ hb0 hd0]
  algebraMap_mem' c := ⟨algebraMap k K' c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases h : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [h]⟩
    · exact ⟨b, hb, a, ha, h, by rw [inv_div]⟩

theorem spansFractionField_of_isPureTranscendentalExtension (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPureTranscendentalExtension i v) (A : Subalgebra k K) (hA : SpansFractionField A)
    (S : Subalgebra k K') (hAS : ∀ f ∈ A, i f ∈ S) (hvS : ∀ a, v a ∈ S) : SpansFractionField S := by
  intro x
  have hle : adjoin k (Set.range i ∪ Set.range v) ≤ fractionIntermediateField S := by
    rw [adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA f
      refine ⟨i a, hAS a ha, i b, hAS b hb, (map_ne_zero_iff i i.toRingHom.injective).2 hb0, ?_⟩
      rw [map_div₀]
    · exact ⟨v a, hvS a, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hV.2] at hle
  exact hle (mem_top (x := x))

section
variable (w : Desingularization.LogRegularModels.SeminormPoint k K) (hw : w.R = ⊤)
include hw

theorem isUnitIn_ring_of_ne_zero (x : K) (hx : x ≠ 0) : Desingularization.LogRegularModels.IsUnitIn w.R x := by
  rw [hw]; exact ⟨trivial, hx, trivial⟩

theorem map_mul (x y : K) : w.v (x * y) = w.v x * w.v y := w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem map_add_le_max (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) := w.add x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem map_pos_of_ne_zero (x : K) (hx : x ≠ 0) : 0 < w.v x := by
  rcases (w.nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    have := (w.supp x (by rw [hw]; trivial)).1 h.symm
    exact this (isUnitIn_ring_of_ne_zero w hw x hx)

theorem map_inv (x : K) (hx : x ≠ 0) : w.v x⁻¹ = (w.v x)⁻¹ := by
  have h := map_mul w hw x x⁻¹
  rw [mul_inv_cancel₀ hx, w.one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem map_div (x y : K) (hy : y ≠ 0) : w.v (x / y) = w.v x / w.v y := by
  rw [div_eq_mul_inv, map_mul w hw, map_inv w hw y hy, div_eq_mul_inv]

theorem map_neg_one : w.v (-1) = 1 := by
  have h := map_mul w hw (-1) (-1)
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith

theorem map_neg (x : K) : w.v (-x) = w.v x := by
  rw [neg_eq_neg_one_mul, map_mul w hw, map_neg_one w hw, one_mul]

theorem map_add_lt_one_iff (a b : K) (hb : w.v b < 1) : w.v (a + b) < 1 ↔ w.v a < 1 := by
  constructor
  · intro h
    have e : a = (a + b) + -b := by ring
    rw [e]
    calc w.v ((a + b) + -b) ≤ max (w.v (a + b)) (w.v (-b)) := map_add_le_max w hw _ _
      _ < 1 := by rw [map_neg w hw]; exact max_lt h hb
  · intro h
    calc w.v (a + b) ≤ max (w.v a) (w.v b) := map_add_le_max w hw _ _
      _ < 1 := max_lt h hb

end

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsGaussExtensionLift
