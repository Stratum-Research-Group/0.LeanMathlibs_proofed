import Desingularization.CompleteValuedFields.AlgEquivRestrictExtend

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem det_mul_eq_sum_prod_mul_det {T α : Type*} [Fintype T] [DecidableEq T] [Fintype α] [DecidableEq α]
    (A : Matrix T α P) (B : Matrix α T P) :
    (A * B).det = ∑ r : T → α, (∏ τ, B (r τ) τ) * (Matrix.of fun σ τ => A σ (r τ)).det := by
  rw [← Matrix.det_transpose]
  have h1 : (A * B).transpose = Matrix.of (fun τ => ∑ a, B a τ • fun σ => A σ a) := by
    ext τ σ; simp [Matrix.mul_apply, mul_comm, Finset.sum_apply]
  rw [h1]
  have hm := (Matrix.detRowAlternating (n := T) (R := P)).toMultilinearMap.map_sum
    (fun τ a => B a τ • fun σ => A σ a)
  change Matrix.detRowAlternating _ = _
  simp only [AlternatingMap.coe_multilinearMap] at hm
  refine Eq.trans hm ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := T) (R := P)).toMultilinearMap.map_smul_univ
    (fun τ => B (r τ) τ) (fun τ σ => A σ (r τ))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  rw [h2, smul_eq_mul, ← Matrix.det_transpose (Matrix.of fun σ τ => A σ (r τ))]
  rfl

theorem exists_one_le_norm_det_minor_of_mul_eq_one {T α : Type*} [Fintype T] [DecidableEq T] [Fintype α] [DecidableEq α]
    (A : Matrix T α P) (B : Matrix α T P) (hB : ∀ a τ, ‖B a τ‖ ≤ 1) (hAB : A * B = 1) :
    ∃ r : T → α, 1 ≤ ‖(Matrix.of fun σ τ => A σ (r τ)).det‖ := by
  by_contra h
  simp only [not_exists, not_le] at h
  have := det_mul_eq_sum_prod_mul_det A B
  rw [hAB, Matrix.det_one] at this
  have hlt : ‖∑ r : T → α, (∏ τ, B (r τ) τ) * (Matrix.of fun σ τ => A σ (r τ)).det‖ < 1 := by
    apply norm_sum_lt_one
    intro r _
    rw [norm_mul]
    calc ‖∏ τ, B (r τ) τ‖ * ‖(Matrix.of fun σ τ => A σ (r τ)).det‖
        ≤ 1 * ‖(Matrix.of fun σ τ => A σ (r τ)).det‖ :=
          mul_le_mul_of_nonneg_right (norm_prod_le_one _ _ fun τ _ => hB _ _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h r
  rw [← this, norm_one] at hlt
  exact lt_irrefl _ hlt

end

section
variable {E P : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField P]
  [IsUltrametricDist P] [NormedAlgebra E P] {H : IntermediateField E P} [Algebra.IsIntegral E H]

theorem norm_coeff_le_norm_sum_of_one_le_norm_det {T : Type*} [Fintype T] [DecidableEq T] (e : T → (H →ₐ[E] P)) (w : T → H)
    (hw : ∀ τ, ‖(w τ : P)‖ ≤ 1) (hdet : 1 ≤ ‖(Matrix.of fun σ τ => e σ (w τ)).det‖)
    (c : T → E) (τ : T) : ‖c τ‖ ≤ ‖((∑ τ', c τ' • w τ' : H) : P)‖ := by
  set M : Matrix T T P := Matrix.of fun σ τ => e σ (w τ) with hMdef
  set x : H := ∑ τ', c τ' • w τ' with hx
  have hM : ∀ σ τ, ‖M σ τ‖ ≤ 1 := by
    intro σ τ
    simp only [M, Matrix.of_apply]
    rw [norm_algHom_apply_of_isIntegral _ _ (Algebra.IsIntegral.isIntegral _)]; exact hw τ
  have hdet1 : ‖M.det‖ = 1 := le_antisymm (norm_det_le_one M hM) hdet
  let c' : T → P := fun τ => algebraMap E P (c τ)
  have hy : ∀ σ, e σ x = (M.mulVec c') σ := by
    intro σ
    simp only [x, map_sum, map_smul, Matrix.mulVec, dotProduct, M, Matrix.of_apply, c',
      Algebra.smul_def, mul_comm, AlgHom.commutes]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AlgHom.commutes]; exact mul_comm _ _
  have hadj : M.adjugate.mulVec (M.mulVec c') = M.det • c' := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : M.det * c' τ = ∑ σ, M.adjugate τ σ * e σ x := by
    have := congrFun hadj τ
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hy σ]; rfl
  have hc : ‖c τ‖ = ‖M.det * c' τ‖ := by
    rw [norm_mul, hdet1, one_mul]; simp only [c', norm_algebraMap']
  rw [hc, key]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro σ _
  rw [norm_mul, norm_algHom_apply_of_isIntegral _ _ (Algebra.IsIntegral.isIntegral _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_adjugate_apply_le_one M hM τ σ)

theorem linearIndependent_of_one_le_norm_det {T : Type*} [Fintype T] [DecidableEq T] (e : T → (H →ₐ[E] P)) (w : T → H)
    (hw : ∀ τ, ‖(w τ : P)‖ ≤ 1) (hdet : 1 ≤ ‖(Matrix.of fun σ τ => e σ (w τ)).det‖) :
    LinearIndependent E w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc τ
  have := norm_coeff_le_norm_sum_of_one_le_norm_det e w hw hdet c τ
  rw [hc] at this
  simpa using this

theorem det_entrywise_pow_char {T : Type*} [Fintype T] [DecidableEq T] (p : ℕ) [Fact p.Prime] [CharP P p]
    (M : Matrix T T P) : (Matrix.of fun σ τ => M σ τ ^ p).det = M.det ^ p := by
  have := RingHom.map_det (frobenius P p) M
  rw [frobenius_def] at this
  rw [this]; rfl

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
