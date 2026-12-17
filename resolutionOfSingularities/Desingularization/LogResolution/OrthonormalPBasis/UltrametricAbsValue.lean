import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower
open Finset

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

structure IsUltrametricAbsValue {E : Type u} [Field E] (N : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  one : N 1 = 1
  add : ∀ x y, N (x + y) ≤ max (N x) (N y)
  mul : ∀ x y, N (x * y) = N x * N y

lemma IsUltrametricAbsValue.map_pow {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) (x : E) (k : ℕ) :
    N (x ^ k) = N x ^ k := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, h.mul, ih, pow_succ]

lemma IsUltrametricAbsValue.sum_le_of_forall_le {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) {ι : Type} (s : Finset ι)
    (f : ι → E) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i ∈ s, N (f i) ≤ M) : N (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, hM]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h.add _ _).trans (max_le (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi)))

lemma IsUltrametricAbsValue.mul_le_of_le_one_of_le {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) (x y : E) (M : ℝ)
    (hx : N x ≤ 1) (hy : N y ≤ M) : N (x * y) ≤ M := by
  rw [h.mul]
  calc N x * N y ≤ 1 * N y := mul_le_mul_of_nonneg_right hx (h.nonneg y)
    _ ≤ M := by linarith

lemma apply_le_of_injective_of_linear_combination_le {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) {N : E → ℝ} (hN : IsUltrametricAbsValue N)
    (hφ : ∀ c, N (φ c) ≤ 1) {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] (α : ι → β → κ) (hinj : ∀ x : ι → κ, (∀ b, ∑ l, α l b * x l = 0) → x = 0)
    (y : ι → E) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ b, N (∑ l, φ (α l b) * y l) ≤ M) (l₀ : ι) :
    N (y l₀) ≤ M := by
  let A : Matrix β ι κ := fun b l => α l b
  have hker : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hinj
    intro b
    have := congrFun hx b
    change (Matrix.mulVec A x) b = 0 at this
    simpa [Matrix.mulVec, dotProduct, A, mul_comm] using this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let L : ι → β → κ := fun l b => g (fun j => if b = j then 1 else 0) l
  have hid : ∀ l, ∑ b, L l₀ b * α l b = if l = l₀ then 1 else 0 := by
    intro l
    have h1 := congrArg (fun x => x l₀) (LinearMap.congr_fun hg (fun j => if l = j then 1 else 0))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    have h2 : Matrix.mulVecLin A (fun j => if l = j then 1 else 0) = fun b => α l b := by
      funext b
      change (Matrix.mulVec A _) b = _
      simp [Matrix.mulVec, dotProduct, A]
    rw [h2] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [L]; ring
  have hy : y l₀ = ∑ b, φ (L l₀ b) * ∑ l, φ (α l b) * y l := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ l, ∑ b, φ (L l₀ b) * (φ (α l b) * y l) = φ (∑ b, L l₀ b * α l b) * y l := by
      intro l; rw [map_sum, sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    simp_rw [this, hid]
    simp
  rw [hy]
  exact hN.sum_le_of_forall_le _ _ M hM0 fun b _ => hN.mul_le_of_le_one_of_le _ _ M (hφ _) (hM b)

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent
