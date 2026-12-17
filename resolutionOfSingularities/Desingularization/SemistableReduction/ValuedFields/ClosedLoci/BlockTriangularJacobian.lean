import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BlockRenaming
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_det_le_one {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ Q)
    (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one Q _) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

variable {n j : ℕ} (hj : j ≤ n)

def baseEquiv : Fin j ≃ {b : Fin n // (b : ℕ) < j} where
  toFun l := ⟨embedding hj l, l.2⟩
  invFun b := ⟨b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem isBlockTriangular_jacobian (A B : Matrix (Fin j) (Fin j) Q) (T : Matrix (Fin n) (Fin n) Q)
    (hT : ∀ a b, ‖T a b‖ ≤ 1) (hdT : ‖T.det‖ = 1) (hB : B.det ≠ 0)
    (H : ∀ m (b : Fin n), ∑ l, A m l * T (embedding hj l) b = if h : (b : ℕ) < j then B m ⟨b, h⟩ else 0) :
    ‖(T.submatrix (embedding hj) (embedding hj)).det‖ = 1 ∧ A.det * (T.submatrix (embedding hj) (embedding hj)).det = B.det := by
  set Tu := T.submatrix (embedding hj) (embedding hj) with hTu
  have hAB : A * Tu = B := by
    ext m b
    rw [Matrix.mul_apply]
    have := H m (embedding hj b)
    rw [dif_pos (show ((embedding hj b : Fin n) : ℕ) < j from b.2)] at this
    exact this
  have hdet : A.det * Tu.det = B.det := by rw [← Matrix.det_mul, hAB]
  refine ⟨?_, hdet⟩
  have hA : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hB ?_
    rw [← hdet, h0, zero_mul]
  have hoff : ∀ (l : Fin j) (b : Fin n), ¬ (b : ℕ) < j → T (embedding hj l) b = 0 := by
    intro l b hb
    set v : Matrix (Fin j) Unit Q := fun l _ => T (embedding hj l) b
    have hv : A * v = 0 := by
      ext m u
      rw [Matrix.mul_apply]
      have := H m b
      rw [dif_neg hb] at this
      exact this
    have : v = 0 := by
      rw [← Matrix.nonsing_inv_mul_cancel_left A v hA, hv, Matrix.mul_zero]
    exact congrFun (congrFun this l) ()
  let e := Equiv.sumCompl (fun b : Fin n => (b : ℕ) < j)
  have hsplit : T.det = Tu.det * (T.submatrix (Subtype.val : {b : Fin n // ¬ (b : ℕ) < j} → Fin n)
      Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self e T]
    rw [← Matrix.fromBlocks_toBlocks (T.submatrix e e)]
    have h12 : (T.submatrix e e).toBlocks₁₂ = 0 := by
      ext a b
      simp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply]
      exact hoff ⟨a.1, a.2⟩ b.1 b.2
    rw [h12, Matrix.det_fromBlocks_zero₁₂]
    congr 1
    rw [hTu, ← Matrix.det_submatrix_equiv_self (baseEquiv hj)]
    rfl
  have h1 := norm_det_le_one Tu (fun a b => hT _ _)
  have h2 := norm_det_le_one (T.submatrix (Subtype.val : {b : Fin n // ¬ (b : ℕ) < j} → Fin n)
      Subtype.val) (fun a b => hT _ _)
  rw [hsplit, norm_mul] at hdT
  by_contra hne
  have hlt : ‖Tu.det‖ < 1 := lt_of_le_of_ne h1 hne
  have : ‖Tu.det‖ * ‖(T.submatrix (Subtype.val : {b : Fin n // ¬ (b : ℕ) < j} → Fin n)
      Subtype.val).det‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
  linarith

end

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_rename {f : GlobalFrames.series j P} (hf : IsBounded f) : IsBounded (rename (embedding hj) f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max C 0, fun K => ?_⟩
  by_cases hK : IsInBall (j := j) K
  · rw [coeff_rename_of_mem_range hj _ hK]
    exact (hC _).trans (le_max_left _ _)
  · rw [coeff_rename_of_not_mem_range hj _ hK, norm_zero]
    exact le_max_right _ _

lemma constantCoeff_comp {m : ℕ} (τ : Fin m → GlobalFrames.series m P) (f : GlobalFrames.series m P) :
    constantCoeff (GlobalFrames.comparison τ f) = evalAt (fun l => constantCoeff (τ l)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_comp]
  unfold evalAt
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [SeriesComposition.monomialSet, Finsupp.prod, map_prod, map_pow]

lemma coeff_one_eq_sum {σ : Type} (b : σ) (g : MvPowerSeries σ P) :
    coeff (Finsupp.single b 1) g = constantCoeff (pairing b g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp

variable [CompleteSpace P]

theorem coeff_one_comp_rename (τ : Fin n → GlobalFrames.series n P) (hτ : ∀ m, GlobalFrames.IsIntegral (τ m))
    (hτ0 : ∀ m, ‖constantCoeff (τ m)‖ < 1) {f : GlobalFrames.series j P} (hf : IsBounded f) (b : Fin n) :
    coeff (Finsupp.single b 1) (GlobalFrames.comparison τ (rename (embedding hj) f)) =
      ∑ l : Fin j, evalAt (fun m => constantCoeff (τ (embedding hj m))) (pairing l f) *
        coeff (Finsupp.single b 1) (τ (embedding hj l)) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := SeriesComposition.exists_radius hτ0
  have hA : SeriesComposition.IsAdmissible ρ τ := fun m => ⟨hτ m, hρ m⟩
  rw [coeff_one_eq_sum, SeriesComposition.pderiv_comp hA hρ0 hρ1 (hasBoundedCoeffs_rename hj hf), map_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (embedding hj))) ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, constantCoeff_comp, pderiv_rename_fst, eval_rename, ← coeff_one_eq_sum]
  · intro a _ ha
    have hl : j ≤ (a : ℕ) := by
      by_contra h
      exact ha (Finset.mem_map.2 ⟨⟨a, by omega⟩, Finset.mem_univ _, rfl⟩)
    rw [pderiv_rename_of_not_mem hj hl, SeriesComposition.comp_zero, zero_mul, map_zero]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
