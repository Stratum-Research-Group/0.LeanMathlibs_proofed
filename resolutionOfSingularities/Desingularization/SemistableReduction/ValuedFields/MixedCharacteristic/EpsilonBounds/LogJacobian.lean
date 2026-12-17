import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.DeterminantValuation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem order_ne_zero (C : MonomialChart w K) (i : C.Index) : C.valuation i ≠ 0 := by
  rcases i with i | i
  · exact C.x_ne_zero i
  · exact one_ne_zero

theorem card_index (C : MonomialChart w K) : Fintype.card C.Index = C.r + C.c + C.s := by simp [add_assoc]

theorem card_eq (C C' : MonomialChart w K) : Fintype.card C.Index = Fintype.card C'.Index := by
  rw [card_index, card_index]
  have := C.dim_eq.trans C'.dim_eq.symm
  exact_mod_cast this

theorem isLogJacobian_iff (C C' : MonomialChart w K) (J : Ω) : C.IsLogJacobian C' J ↔
    ∃ (e : C.Index ≃ C'.Index) (d' : C'.Index → Derivation k K Ω), C'.IsDual d' ∧ J = ((jacobianMatrix C C' d').submatrix id e).det := by
  constructor
  · rintro ⟨e, d, τ, hd, hτ, rfl⟩
    have : τ = parameterInField C := funext fun i => Subtype.ext (hτ i)
    subst this
    exact ⟨e, d, hd, rfl⟩
  · rintro ⟨e, d, hd, rfl⟩
    exact ⟨e, d, parameterInField C, hd, fun _ => rfl, rfl⟩

theorem jacobianMatrix_mul (hD : ValuationCharts.IsDualBasis k Ω w) (C C' C'' : MonomialChart w K) {d' : C'.Index → Derivation k K Ω}
    (d'' : C''.Index → Derivation k K Ω) (hd' : C'.IsDual d') : jacobianMatrix C C' d' * jacobianMatrix C' C'' d'' = jacobianMatrix C C'' d'' := by
  ext i l
  have h := ((hD K C').2 d' hd').2.2.2.2 (d'' l) (parameterInField C') (fun _ => rfl) (parameterInField C i)
  simp only [Matrix.mul_apply, jacobianMatrix, Matrix.of_apply]
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem jacobianMatrix_self (C : MonomialChart w K) {d : C.Index → Derivation k K Ω} (hd : C.IsDual d) : jacobianMatrix C C d = 1 := by
  ext i j
  simp only [jacobianMatrix, Matrix.of_apply, hd j i (parameterInField C i) rfl, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [order_ne_zero]
  · rw [if_neg (Ne.symm h), if_neg h, zero_div]

theorem isLogJacobian_self (hD : ValuationCharts.IsDualBasis k Ω w) (C : MonomialChart w K) : C.IsLogJacobian C 1 := by
  obtain ⟨d, hd⟩ := (hD K C).1
  refine (isLogJacobian_iff C C 1).2 ⟨Equiv.refl _, d, hd, ?_⟩
  rw [jacobianMatrix_self C hd]
  simp

theorem jacobian_unique (hD : ValuationCharts.IsDualBasis k Ω w) : HasUniqueJacobian k Ω w := by
  intro K C C'
  refine ⟨?_, fun J₁ J₂ h₁ h₂ => ?_⟩
  · obtain ⟨d, hd⟩ := (hD K C').1
    exact ⟨_, (isLogJacobian_iff C C' _).2 ⟨Fintype.equivOfCardEq (card_eq C C'), d, hd, rfl⟩⟩
  · obtain ⟨e₁, d₁, hd₁, rfl⟩ := (isLogJacobian_iff C C' _).1 h₁
    obtain ⟨e₂, d₂, hd₂, rfl⟩ := (isLogJacobian_iff C C' _).1 h₂
    obtain rfl := ((hD K C').2 d₁ hd₁).2.2.2.1 d₂ hd₂
    exact valuation_det_one w _ _ _

theorem jacobian_mul (hD : ValuationCharts.IsDualBasis k Ω w) : IsJacobianMultiplicative k Ω w := by
  intro K C C' C'' J J' J'' h h' h''
  obtain ⟨e₁, d₁, hd₁, rfl⟩ := (isLogJacobian_iff C C' _).1 h
  obtain ⟨e₂, d₂, hd₂, rfl⟩ := (isLogJacobian_iff C' C'' _).1 h'
  obtain ⟨e₃, d₃, hd₃, rfl⟩ := (isLogJacobian_iff C C'' _).1 h''
  obtain rfl := ((hD K C'').2 d₂ hd₂).2.2.2.1 d₃ hd₃
  rw [← jacobianMatrix_mul hD C C' C'' d₃ hd₁, ← Matrix.submatrix_mul_equiv _ _ id e₁ e₃, Matrix.det_mul, map_mul,
    valuation_det_sub w _ e₁ e₃ e₂]

theorem jacobianMatrix_le (C C' : MonomialChart w K) {d : C.Index → Derivation k K Ω} {M : ℝ≥0}
    (hM : ∀ i (f : K), w (d i f) ≤ M * w (f : Ω)) (i : C'.Index) (j : C.Index) : w (jacobianMatrix C' C d i j) ≤ M := by
  simp only [jacobianMatrix, Matrix.of_apply, map_div₀]
  have h := hM j (parameterInField C' i)
  rcases i with i | i
  · have hx : 0 < w (C'.x i) := pos_iff_ne_zero.2 (by simpa using C'.x_ne_zero i)
    exact (div_le_iff₀ hx).2 h
  · have h1 : w (C'.parameter (Sum.inr i)) ≤ 1 := C'.le_one (C'.t_mem _)
    have h2 : w (C'.valuation (Sum.inr i)) = 1 := map_one w
    rw [h2, div_one]
    exact h.trans (mul_le_of_le_one_right zero_le h1)

theorem jacobian_le_bound (hD : ValuationCharts.IsDualBasis k Ω w) : HasBoundedJacobian k Ω w := by
  intro K C d M hd hM C' J hJ
  have hJ' : C'.IsLogJacobian C ((jacobianMatrix C' C d).submatrix id (Fintype.equivOfCardEq (card_eq C' C))).det :=
    (isLogJacobian_iff C' C _).2 ⟨_, d, hd, rfl⟩
  have h1 := jacobian_mul hD K C C' C J _ 1 hJ hJ' (isLogJacobian_self hD C)
  rw [map_one] at h1
  have h2 := valuation_det_le w ((jacobianMatrix C' C d).submatrix id (Fintype.equivOfCardEq (card_eq C' C))) M
    (fun i j => jacobianMatrix_le C C' hM _ _)
  rw [card_eq C' C, card_index] at h2
  rw [h1, mul_comm]
  gcongr

theorem isLogJacobian_ne_zero (hD : ValuationCharts.IsDualBasis k Ω w) {C C' : MonomialChart w K} {J : Ω} (hJ : C.IsLogJacobian C' J) : J ≠ 0 := by
  obtain ⟨J', hJ'⟩ := (jacobian_unique hD K C' C).1
  have h1 := jacobian_mul hD K C C' C J J' 1 hJ hJ' (isLogJacobian_self hD C)
  rintro rfl
  simp at h1

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant
