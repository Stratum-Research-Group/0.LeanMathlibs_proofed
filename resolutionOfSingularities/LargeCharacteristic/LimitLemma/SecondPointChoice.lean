import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace SecondPointChoice

private theorem secondPointChoice_eval_bind₁ {σ τ R : Type*} [CommSemiring R] (v : τ → R)
    (g : σ → MvPolynomial τ R) (F : MvPolynomial σ R) :
    MvPolynomial.eval v (MvPolynomial.bind₁ g F) =
      MvPolynomial.eval (fun s => MvPolynomial.eval v (g s)) F :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id R) v g F

theorem exists_subst_ne_zero {k₀ k₁ : Type*} [Field k₀] [Field k₁] [Infinite k₀] (j : k₀ →+* k₁)
    {N : ℕ} (B : Finset (Fin N)) (A : Matrix (Fin N) (Fin N) k₁) (hA : IsUnit A.det)
    (y : Fin N → k₁) (hy : y ≠ 0) (F : MvPolynomial (Fin N) k₁) (hF : F ≠ 0) :
    ∃ u : Matrix (Fin N) (Fin N) k₀, IsUnit u.det ∧
      MvPolynomial.bind₁ (fun s => if s ∈ B then MvPolynomial.C ((A * u.map j).mulVec y s)
        else MvPolynomial.X s) F ≠ 0 := by
  classical
  have hj : Function.Injective j := j.injective
  have : Infinite k₁ := Infinite.of_injective j hj
  obtain ⟨w, hw⟩ : ∃ w : Fin N → k₁, MvPolynomial.eval w F ≠ 0 := by
    by_contra! h
    exact hF (MvPolynomial.funext fun x => by rw [h x, map_zero])
  obtain ⟨t, ht⟩ : ∃ t, y t ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  let L : Fin N → MvPolynomial (Fin N × Fin N) k₁ := fun s =>
    ∑ a, ∑ b, MvPolynomial.C (A s a * y b) * MvPolynomial.X (a, b)
  let g : Fin N → MvPolynomial (Fin N × Fin N) k₁ := fun s =>
    if s ∈ B then L s else MvPolynomial.C (w s)
  have hL : ∀ (v : Fin N × Fin N → k₁) s,
      MvPolynomial.eval v (L s) = (A * Matrix.of fun a b => v (a, b)).mulVec y s := by
    intro v s
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hG : ∀ v : Fin N × Fin N → k₁, MvPolynomial.eval v (MvPolynomial.bind₁ g F) =
      MvPolynomial.eval (fun s => if s ∈ B then (A * Matrix.of fun a b => v (a, b)).mulVec y s
        else w s) F := by
    intro v
    rw [secondPointChoice_eval_bind₁]
    refine congrArg (fun x => MvPolynomial.eval x F) (funext fun s => ?_)
    by_cases hs : s ∈ B
    · simp only [g, hs, if_true, hL]
    · simp only [g, hs, if_false, MvPolynomial.eval_C]
  let M : Matrix (Fin N) (Fin N) k₁ := A⁻¹ * Matrix.of fun i b => if b = t then w i / y t else 0
  have hAM : (A * M).mulVec y = w := by
    have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
    have hM : A * M = Matrix.of fun i b => if b = t then w i / y t else 0 := by
      simp only [M, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
    rw [hM]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact div_mul_cancel₀ (w i) ht
  have hG0 : MvPolynomial.bind₁ g F ≠ 0 := by
    intro h0
    have h1 := hG (fun p => M p.1 p.2)
    rw [h0, map_zero] at h1
    apply hw
    rw [h1]
    refine congrArg (fun x => MvPolynomial.eval x F) (funext fun s => ?_)
    have hs' : (A * Matrix.of fun a b => M a b).mulVec y s = w s := by
      exact congrFun hAM s
    by_cases hs : s ∈ B
    · simp only [hs, if_true, hs']
    · simp only [hs, if_false]
  let P : MvPolynomial (Fin N × Fin N) k₁ :=
    (Matrix.mvPolynomialX (Fin N) (Fin N) k₁).det * MvPolynomial.bind₁ g F
  have hP0 : P ≠ 0 := mul_ne_zero (Matrix.det_mvPolynomialX_ne_zero (Fin N) k₁) hG0
  obtain ⟨v, hv, hPv⟩ : ∃ v ∈ Set.pi Set.univ (fun _ : Fin N × Fin N => Set.range j),
      MvPolynomial.eval v P ≠ 0 := by
    by_contra! h
    apply hP0
    exact MvPolynomial.funext_set (fun _ => Set.range j)
      (fun _ => Set.infinite_range_of_injective hj) (fun x hx => by rw [h x hx, map_zero])
  choose u hu using fun p => hv p (Set.mem_univ p)
  let U : Matrix (Fin N) (Fin N) k₀ := Matrix.of fun a b => u (a, b)
  have hU : U.map j = Matrix.of fun a b => v (a, b) := by
    ext a b
    simp only [U, Matrix.map_apply, Matrix.of_apply, hu]
  simp only [P, map_mul, Matrix.eval_det_mvPolynomialX, hG] at hPv
  refine ⟨U, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro hdet
    apply left_ne_zero_of_mul hPv
    rw [← hU, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  · intro h0
    apply right_ne_zero_of_mul hPv
    have h1 := congrArg (MvPolynomial.eval w) h0
    rw [secondPointChoice_eval_bind₁, map_zero] at h1
    rw [← h1, hU]
    refine congrArg (fun x => MvPolynomial.eval x F) (funext fun s => ?_)
    by_cases hs : s ∈ B
    · simp only [hs, if_true, MvPolynomial.eval_C]
    · simp only [hs, if_false, MvPolynomial.eval_X]

end SecondPointChoice

end LargeCharacteristic

end
