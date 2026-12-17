import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FlattenExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_integerSubalgebra_of_adjoin_eq_top {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'}
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (Q : Subalgebra vk.integer K')
    (hinv : ∀ x ∈ Q, x⁻¹ ∈ Q) (hi : ∀ f, i f ∈ Q) (hv : ∀ b, v b ∈ Q) (x : K') : x ∈ Q := by
  have hk : ∀ c : k, algebraMap k K' c ∈ Q := fun c => by
    rcases le_total (vk c) 1 with h | h
    · exact Q.algebraMap_mem (⟨c, h⟩ : vk.integer)
    · have h' : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
      have h2 := hinv _ (Q.algebraMap_mem (⟨c⁻¹, h'⟩ : vk.integer))
      have e : (algebraMap vk.integer K' ⟨c⁻¹, h'⟩)⁻¹ = algebraMap k K' c := by
        show (algebraMap k K' c⁻¹)⁻¹ = _
        rw [map_inv₀, inv_inv]
      rwa [e] at h2
  let F : IntermediateField k K' :=
    { carrier := Q
      mul_mem' := fun ha hb => Q.mul_mem ha hb
      add_mem' := fun ha hb => Q.add_mem ha hb
      algebraMap_mem' := hk
      inv_mem' := hinv }
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact hi f
    · exact hv b
  rw [hV] at hle
  exact hle (IntermediateField.mem_top (x := x))

omit [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] in
theorem mem_fieldSubalgebra_of_adjoin_eq_top {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'}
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

theorem algHom_apply_eq_of_adjoin_eq_top {ι : Type} {A : Type*} [CommRing A] [Algebra k A] {i : K →ₐ[k] K'} {v : ι → K'}
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (φ ψ : K' →ₐ[k] A)
    (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : ∀ b, φ (v b) = ψ (v b)) (x : K') : φ x = ψ x := by
  refine mem_fieldSubalgebra_of_adjoin_eq_top hV (AlgHom.equalizer φ ψ) (fun y hy => ?_) h1 h2 x
  change φ y⁻¹ = ψ y⁻¹
  change φ y = ψ y at hy
  by_cases h0 : y = 0
  · rw [h0, inv_zero, map_zero, map_zero]
  · have e1 : φ y * φ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have e2 : ψ y * ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ y⁻¹ = φ y⁻¹ * (ψ y * ψ y⁻¹) := by rw [e2, mul_one]
      _ = (φ y * φ y⁻¹) * ψ y⁻¹ := by rw [hy]; ring
      _ = ψ y⁻¹ := by rw [e1, one_mul]

def fractionIntermediateField (S : Subalgebra vk.integer K') : IntermediateField k K' where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' c := by
    obtain ⟨n, hn, d, hd, hd0, h⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.exists_mul_algebraMap_eq S c
    exact ⟨n, hn, d, hd, hd0, by rw [eq_div_iff hd0, mul_comm]; exact h⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases h : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [h]⟩
    · exact ⟨b, hb, a, ha, h, by rw [inv_div]⟩

theorem isFractionSubalgebra_of_isPurelyTranscendentalBy (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPurelyTranscendentalBy i v) (A : Subalgebra vk.integer K) (hA : IsFractionSubalgebra A)
    (S : Subalgebra vk.integer K') (hAS : ∀ f ∈ A, i f ∈ S) (hvS : ∀ a, v a ∈ S) : IsFractionSubalgebra S := by
  intro x
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ fractionIntermediateField S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA f
      refine ⟨i a, hAS a ha, i b, hAS b hb, (map_ne_zero_iff i i.toRingHom.injective).2 hb0, ?_⟩
      rw [map_div₀]
    · exact ⟨v a, hvS a, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hV.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

section
variable {w : SeminormPoint vk K} (hw : w.R = ⊤)
include hw

theorem toFun_zero : w.v 0 = 0 :=
  (w.supp 0 (by rw [hw]; trivial)).2 (fun h => h.2.1 rfl)

theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y := w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem toFun_add_le_max (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) := w.add x (by rw [hw]; trivial) y (by rw [hw]; trivial)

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
    exact (toFun_add_le_max hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
