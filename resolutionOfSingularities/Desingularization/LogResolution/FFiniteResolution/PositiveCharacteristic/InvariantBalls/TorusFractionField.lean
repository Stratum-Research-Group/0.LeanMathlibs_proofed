import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FlattenSum
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_of_adjoin_eq_top {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'}
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (Q : Subalgebra k K')
    (hinv : ∀ x ∈ Q, x⁻¹ ∈ Q) (hi : ∀ f, i f ∈ Q) (hv : ∀ b, v b ∈ Q) (x : K') : x ∈ Q := by
  let F : IntermediateField k K' := Q.toIntermediateField hinv
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact hi f
    · exact hv b
  rw [hV] at hle
  exact hle (IntermediateField.mem_top (x := x))

def fractionField (S : Subalgebra k K') : IntermediateField k K' where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' c := ⟨algebraMap k K' c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases h : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [h]⟩
    · exact ⟨b, hb, a, ha, h, by rw [inv_div]⟩

theorem isFractionSubalgebra_of_isPureTranscendentalBy (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPureTranscendentalBy i v) (A : Subalgebra k K) (hA : IsFractionSubalgebra A)
    (S : Subalgebra k K') (hAS : ∀ f ∈ A, i f ∈ S) (hvS : ∀ a, v a ∈ S) : IsFractionSubalgebra S := by
  intro x
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ fractionField S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA f
      refine ⟨i a, hAS a ha, i b, hAS b hb, (map_ne_zero_iff i i.toRingHom.injective).2 hb0, ?_⟩
      rw [map_div₀]
    · exact ⟨v a, hvS a, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hV.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

section
variable {w : SeminormPoint k K} (hw : w.R = ⊤)
include hw

theorem toFun_zero : w.v 0 = 0 :=
  (w.supp 0 (by rw [hw]; trivial)).2 (fun h => h.2.1 rfl)

theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem toFun_add_le (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) :=
  w.add x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem toFun_inv (x : K) : w.v x⁻¹ = (w.v x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, toFun_zero hw, inv_zero]
  · have := toFun_mul hw x x⁻¹
    rw [mul_inv_cancel₀ hx, w.one] at this
    exact eq_inv_of_mul_eq_one_right this.symm

theorem toFun_div (x y : K) : w.v (x / y) = w.v x / w.v y := by
  rw [div_eq_mul_inv, toFun_mul hw, toFun_inv hw, div_eq_mul_inv]

theorem toFun_pow (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, toFun_mul hw, ih, pow_succ]

theorem toFun_sum_le {α : Type*} (s : Finset α) (g : α → K) (t : ℝ) (ht : 0 ≤ t) (h : ∀ a ∈ s, w.v (g a) ≤ t) :
    w.v (∑ a ∈ s, g a) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, toFun_zero hw]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
