import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobianDeterminant
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.LogJacobian
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_isLogJacobian_valuation_eq_of_isProductChart (hD : DualDerivationsExistUnique k Ω w) {K : IntermediateField k Ω} {a : Ω}
    (C C2 : MonomialChart w K) (C' C2' : MonomialChart w (K ⊔ k⟮a⟯)) (hP : IsProductChart C a C') (hP2 : IsProductChart C2 a C2')
    {Jz : Ω} (hJz : C'.IsLogJacobian C2' Jz) : ∃ J, C.IsLogJacobian C2 J ∧ w J = w Jz := by
  have hKL : K ≤ K ⊔ k⟮a⟯ := le_sup_left
  have haL : a ∈ K ⊔ k⟮a⟯ := (le_sup_right : (k⟮a⟯ : IntermediateField k Ω) ≤ K ⊔ k⟮a⟯) (IntermediateField.mem_adjoin_simple_self k a)
  let φ : ∀ D : MonomialChart w K, Option D.CoordinateIndex → ↥(K ⊔ k⟮a⟯) := fun D o =>
    Option.elim o ⟨a, haL⟩ fun i => IntermediateField.inclusion hKL (coordInField D i)
  have hφ : ∀ (D : MonomialChart w K) o, (φ D o : Ω) = Option.elim o a D.coordinates := by
    intro D o; cases o <;> rfl
  let ν : ∀ D : MonomialChart w K, Option D.CoordinateIndex → Ω := fun D o => Option.elim o a D.logNormalizer
  obtain ⟨e', he'⟩ := hP.2.2.2.2
  obtain ⟨e2', he2'⟩ := hP2.2.2.2.2
  obtain ⟨e₁₂, d2', τ', hd2', hτ', rfl⟩ := hJz
  obtain ⟨d', hd'⟩ := (hD _ C').1
  obtain ⟨d2, hd2⟩ := (hD K C2).1
  let eC := indexEquiv C C2
  let E1 : Option C.CoordinateIndex ≃ Option C2.CoordinateIndex := Equiv.optionCongr eC
  let E2 : Option C.CoordinateIndex ≃ C2'.CoordinateIndex := E1.trans e2'
  let T : Matrix (Option C.CoordinateIndex) C2'.CoordinateIndex Ω := of fun i m => d2' m (φ C i) / ν C i
  let A1 : Matrix (Option C.CoordinateIndex) C'.CoordinateIndex Ω := of fun i j => d' j (φ C i) / ν C i
  let B1 : Matrix C'.CoordinateIndex C2'.CoordinateIndex Ω := of fun j m => d2' m (τ' j) / C'.logNormalizer j
  have h1 := det_submatrix_eq_mul_of_entrywise_mul T A1 B1 (fun i m => derivation_div_eq_sum_dual_mul hD C' hd' hτ' (d2' m) (φ C i) (ν C i)) e' E2
  have hA1 : w (A1.submatrix id e').det = 1 := he' d' hd' (φ C) (hφ C)
  have hB1 : w (B1.submatrix e' E2).det = w (B1.submatrix (Equiv.refl _) e₁₂).det :=
    valuation_eq_of_eq_or_eq_neg w (det_submatrix_eq_or_eq_neg _ _ _ _ _)
  let B2 : Matrix (Option C2.CoordinateIndex) C2'.CoordinateIndex Ω := of fun j m => d2' m (φ C2 j) / ν C2 j
  let N : Matrix (Option C.CoordinateIndex) (Option C2.CoordinateIndex) Ω := of fun i j =>
    Option.elim i (Option.elim j 1 fun _ => 0) fun i₀ => Option.elim j 0 fun j₀ => d2 j₀ (coordInField C i₀) / C.logNormalizer i₀
  have h2 : ∀ i m, T i m = ∑ j, N i j * B2 j m := by
    intro i m
    rw [Fintype.sum_option]
    rcases i with _ | i₀
    · simp [T, N, B2, ν]
      rfl
    · simp only [T, N, B2, of_apply, Option.elim, zero_mul, zero_add]
      exact derivation_div_eq_sum_dual_mul hD C2 hd2 (fun j => rfl : ∀ j, ((coordInField C2 j : K) : Ω) = C2.coordinates j)
        (restrictDerivation hKL (d2' m)) (coordInField C i₀) (C.logNormalizer i₀)
  have h3 := det_submatrix_eq_mul_of_entrywise_mul T N B2 h2 E1 E2
  have hB2 : w (B2.submatrix E1 E2).det = 1 := by
    rw [show B2.submatrix E1 E2 = (B2.submatrix id e2').submatrix E1 E1 from rfl, det_submatrix_equiv_self]
    exact he2' d2' hd2' (φ C2) (hφ C2)
  have hN : N.submatrix id E1 = optionBlockDiagonal ((jacobianMatrix C d2 (coordInField C)).submatrix id eC) := by
    ext (_ | i) (_ | j) <;> rfl
  refine ⟨((jacobianMatrix C d2 (coordInField C)).submatrix id eC).det, ⟨eC, d2, coordInField C, hd2, fun _ => rfl, rfl⟩, ?_⟩
  have e1 : w (T.submatrix id E2).det = w (B1.submatrix (Equiv.refl _) e₁₂).det := by
    rw [h1, map_mul, hA1, one_mul, hB1]
  have e2 : w (T.submatrix id E2).det = w ((jacobianMatrix C d2 (coordInField C)).submatrix id eC).det := by
    rw [h3, hN, det_optionBlockDiagonal, map_mul, hB2, mul_one]
  rw [← e2, e1]
  rfl

end Desingularization.SemistableReduction.Charts.LogJacobian
