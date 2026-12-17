import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]

section
variable {A : Type u} [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] (hR : ResidueData κ M)

theorem tensorEmbedding_injective : Function.Injective (tensorInclusion (A := A) hR) := by
  intro x y h
  have := congrArg (WithAbs.equiv (denominatorAbsValue A hR)) h
  exact IsFractionRing.injective (M ⊗[κ] A) (FractionRing (M ⊗[κ] A)) this

theorem isFractionRing_finiteField (y : galoisField A hR) : ∃ n d : M ⊗[κ] A, d ≠ 0 ∧ y * tensorInclusion hR d = tensorInclusion hR n := by
  obtain ⟨n, d, hd, h⟩ :=
    exists_eq_div (tensorNorm_mul (algebraicBound κ A) hR.triv hR.res) (fun _ => tensorNorm_eq_zero _) y.ofAbs
  refine ⟨n, d, hd, ?_⟩
  apply WithAbs.ofAbs_injective
  exact h

theorem residueField_equiv_finiteField (y : galoisField A hR) (hy : ‖y‖ ≤ 1) : ∃ r : A, ‖y - algebraInclusion hR r‖ < 1 := by
  obtain ⟨n, d, hd, hyd⟩ := isFractionRing_finiteField hR y
  have hjd : tensorInclusion hR d ≠ 0 := fun h => hd (tensorEmbedding_injective hR (by rw [h, map_zero]))
  by_cases hn : n = 0
  · refine ⟨0, ?_⟩
    have : y = 0 := by
      rw [hn, map_zero] at hyd
      exact (mul_eq_zero.mp hyd).resolve_right hjd
    simp [this]
  set b := algebraicBound κ A
  obtain ⟨l, a, w, hl, ha, hw, hn'⟩ := tensorNorm_eq_of_decomposition b hR.triv hR.res n hn
  obtain ⟨l', a', w', hl', ha', hw', hd'⟩ := tensorNorm_eq_of_decomposition b hR.triv hR.res d hd
  have hl'0 : l' ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at hl'
    exact hd ((tensorNorm_eq_zero b).mp hl'.symm)
  have hnorm : ‖y‖ = ‖l‖ / ‖l'‖ := by
    have h1 : ‖y‖ * ‖tensorInclusion hR d‖ = ‖tensorInclusion hR n‖ := by rw [← norm_mul, hyd]
    rw [norm_tensorEmbedding, norm_tensorEmbedding, ← hl, ← hl'] at h1
    have : (0 : ℝ) < ‖l'‖ := norm_pos_iff.mpr hl'0
    rw [eq_div_iff this.ne']
    exact_mod_cast h1
  set q := l / l'
  have hq : ‖q‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, ← hnorm]
    exact hy
  obtain ⟨c, hc⟩ := hR.res q hq
  refine ⟨algebraMap κ A c * (a / a'), ?_⟩
  set r := algebraMap κ A c * (a / a')
  let am := algebraMap M (M ⊗[κ] A)
  have hsm : ∀ (m : M) (z : M ⊗[κ] A), m • z = am m * z := fun m z => Algebra.smul_def m z
  have hsm' : ∀ m : M, m ⊗ₜ[κ] a = am m * (1 : M) ⊗ₜ[κ] a := fun m => by
    rw [← hsm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hra : (1 : M) ⊗ₜ[κ] r * (1 : M) ⊗ₜ[κ] a' = am (algebraMap κ M c) * (1 : M) ⊗ₜ[κ] a := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have : r * a' = algebraMap κ A c * a := by
      simp only [r]
      field_simp
    rw [this, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one, hsm']
  set z := (q - algebraMap κ M c) • ((1 : M) ⊗ₜ[κ] a) + q • w - (1 : M) ⊗ₜ[κ] r * w'
  have hz : n - (1 : M) ⊗ₜ[κ] r * d = l' • z := by
    rw [hn', hd']
    have hlq : l = l' * q := by
      simp only [q]
      field_simp
    simp only [z, hsm, hlq, map_mul, map_sub]
    linear_combination (-(am l')) * hra
  have hzlt : denominatorNorm b z < 1 := by
    have h1 : denominatorNorm b ((q - algebraMap κ M c) • ((1 : M) ⊗ₜ[κ] a)) < 1 := by
      rw [tensorNorm_smul, tensorNorm_one_tmul b hR.triv ha, mul_one]
      exact hc
    have h2 : denominatorNorm b (q • w) < 1 := by
      rw [tensorNorm_smul]
      exact (mul_le_of_le_one_left zero_le hq).trans_lt hw
    have h3 : denominatorNorm b ((1 : M) ⊗ₜ[κ] r * w') < 1 :=
      (tensorNorm_mul_le b hR.triv _ _).trans_lt (by
        calc denominatorNorm b ((1 : M) ⊗ₜ[κ] r) * denominatorNorm b w' ≤ 1 * denominatorNorm b w' :=
              mul_le_mul_of_nonneg_right (tensorNorm_one_tmul_le b hR.triv r) zero_le
          _ < 1 := by rw [one_mul]; exact hw')
    exact (tensorNorm_sub b _ _).trans_lt (max_lt ((tensorNorm_add b _ _).trans_lt (max_lt h1 h2)) h3)
  have hy' : y - algebraInclusion hR r = tensorInclusion hR (n - (1 : M) ⊗ₜ[κ] r * d) / tensorInclusion hR d := by
    rw [eq_div_iff hjd, sub_mul, hyd, map_sub, map_mul (tensorInclusion (A := A) hR) ((1 : M) ⊗ₜ[κ] r) d]
    rfl
  rw [hy', norm_div, hz, norm_tensorEmbedding, norm_tensorEmbedding, tensorNorm_smul, hd', tensorNorm_smul,
    tensorNorm_eq_iSup b hR.triv ha' hw', mul_one]
  have hpos : (0 : ℝ) < ‖l'‖₊ := by
    rw [coe_nnnorm]
    exact norm_pos_iff.mpr hl'0
  have e : ((‖l'‖₊ * denominatorNorm b z : NNReal) : ℝ) / ‖l'‖₊ = denominatorNorm b z := by
    rw [NNReal.coe_mul]
    field_simp
  rw [e]
  exact_mod_cast hzlt
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
